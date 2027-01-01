#!/usr/bin/env python3
# Copyright (C) 2026 Wayne Fletcher
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <https://www.gnu.org/licenses/>.
"""gStone. Desktop notes stored in one SQLite file.

Database (created on first run):
  ~/.local/share/gstone/database/notes.db

Close the app before editing that file by hand, or use All → Backup database
while the app is open. Restore is in the same menu. Automatic backups go to
~/Documents/GStone Backups.

body column:
  *italic*                         italics, markers stay on one line
  **bold**                         bold, markers stay on one line
  __underline__                    underline, markers stay on one line
  ***both***                       bold and italic
  **__both__**                     bold and underline
  - item                           bullet
  <tab>- nested                    indented bullet
  <tab>indented text               indented line
  two leading spaces               same as one tab
  \\- literal dash                 a line that starts with "- " but is not a bullet
  \\*                              a real asterisk
  \\__                             a real double underscore

Other columns:
  bg_color, text_color             #RRGGBB. Defaults #DDE5B5 and #1C1915.
  font_size                        text size in points. Default 13. Range 8 to 72.
  x, y, width, height              window position and size in pixels
  pinned                           1 keeps the note above other windows
  for_bot, status                  first line Name: text sets for_bot and status open
  source                           app, or the bot that added the note
  images                           packed PNG pictures, or empty
  attachments                      TXT and PDF files kept with the note, or empty
  dismissed                        1 stays off the desktop until opened from All

A note writes itself when typing pauses, when you click away, or when you
close it. Closing the oldest note saves every note and quits. Closing any
other note leaves it in the list and keeps it off the desktop until you
open it from All. http and https addresses open with Ctrl+click, or from
the right-click menu. The stored
text stays plain. Right-click a note to save it as TXT or PDF. Drop a TXT
or PDF file on a note and it is inserted at that spot in the text. The
stored mark is {{gsn:id}}. Save as TXT writes [attachment: name].
Drop an image file, or paste a copied image file, and it is inserted
at that spot in the text, the same way as a screenshot. The picture
keeps its height, so the words before and after it stay visible.
The stored mark is {{gsnp:id}}. Leave that token in place.
"""

from __future__ import annotations

import argparse
import configparser
import errno
import fcntl
import json
import os
import re
import shutil
import signal
import sqlite3
import subprocess
import sys
import tempfile
import time
import zipfile
from urllib.parse import parse_qs, quote, urlparse
from dataclasses import dataclass
from datetime import date, datetime, timedelta, timezone
from pathlib import Path


def qt_load_error_text(err: BaseException) -> str:
    """The real reason Qt did not load, including a missing library name."""
    detail = str(err).strip() or err.__class__.__name__
    return f"gStone Sticky Notes could not load Qt.\n{detail}\n"


try:
    from PySide6.QtCore import (
        QBuffer,
        QByteArray,
        QCoreApplication,
        QEvent,
        QMimeData,
        QObject,
        QPoint,
        QSizeF,
        QSocketNotifier,
        Qt,
        QTimer,
        QUrl,
        Signal,
    )
    from PySide6.QtGui import (
        QColor,
        QContextMenuEvent,
        QDesktopServices,
        QDragEnterEvent,
        QDropEvent,
        QFont,
        QFontMetrics,
        QIcon,
        QImage,
        QImageReader,
        QKeyEvent,
        QKeySequence,
        QMouseEvent,
        QPageSize,
        QPainter,
        QPalette,
        QPdfWriter,
        QPen,
        QPixmap,
        QPyTextObject,
        QShortcut,
        QSyntaxHighlighter,
        QTextBlock,
        QTextCharFormat,
        QTextCursor,
        QTextDocument,
        QTextFormat,
        QTextListFormat,
    )
    from PySide6.QtSvg import QSvgRenderer
    from shiboken6 import isValid
    from PySide6.QtWidgets import (
        QApplication,
        QColorDialog,
        QDialog,
        QDialogButtonBox,
        QFileDialog,
        QFormLayout,
        QFrame,
        QHBoxLayout,
        QLabel,
        QListWidget,
        QListWidgetItem,
        QMainWindow,
        QMenu,
        QMessageBox,
        QPushButton,
        QSizePolicy,
        QSpinBox,
        QSystemTrayIcon,
        QTextBrowser,
        QTextEdit,
        QToolButton,
        QVBoxLayout,
        QWidget,
        QWidgetAction,
    )
except ImportError as err:
    sys.stderr.write(qt_load_error_text(err))
    raise SystemExit(1)


APP_DIR = Path(__file__).resolve().parent
DB_PATH = APP_DIR / "database" / "notes.db"
LOCK_PATH = APP_DIR / "database" / ".app.lock"
IMAGE_MAX_EDGE = 1280
IMAGE_MAX_BYTES = 1_000_000
IMAGE_MAX_COUNT = 4
IMAGE_MAGIC = b"GSNI"
IMAGE_MAGIC_V2 = b"GSNJ"
ATTACH_MAX_BYTES = 10_000_000
ATTACH_MAX_COUNT = 10
ATTACH_MAGIC = b"GSNA"
ATTACH_MAGIC_V2 = b"GSNB"
ATTACH_OBJECT = int(QTextFormat.ObjectTypes.UserObject) + 1
PICTURE_OBJECT = int(QTextFormat.ObjectTypes.UserObject) + 2
PROP_ATTACH_ID = int(QTextFormat.Property.UserProperty) + 1
PROP_ATTACH_NAME = int(QTextFormat.Property.UserProperty) + 2
PROP_PICTURE_ID = int(QTextFormat.Property.UserProperty) + 3
PROP_LIST_LEVEL = int(QTextFormat.Property.UserProperty) + 4
OBJECT_CHAR = "\ufffc"
MARK_RE = re.compile(r"\{\{gsn:([0-9a-f]{8})\}\}")
PICTURE_MARK_RE = re.compile(r"\{\{gsnp:([0-9a-f]{8})\}\}")
_OBJECT_RE = re.compile(r"\{\{gsn(p?):([0-9a-f]{8})\}\}")
CLIP_MAGIC = b"GSNX"
CLIP_MIME = "application/x-gstone-attachment"
XDG_AUTOSTART_DESKTOPS = frozenset(
    {"KDE", "GNOME", "XFCE", "X-Cinnamon", "MATE", "LXQt", "LXDE", "Unity", "Budgie"}
)
ICON_SVG = APP_DIR / "gstone.svg"
HOW_IT_WORKS_PNG = "how-it-works.png"
HELP_MD = APP_DIR / "HELP.md"
APP_NAME = "gStone"
APP_TITLE = "gStone Sticky Notes"
APP_VERSION = "1.35.1"
APP_SOURCE = "app"
# Notes saved by older versions keep the old label. It is not used for a new note.
QUIET_SOURCES = frozenset({APP_SOURCE, "wayne"})
BULLET_INDENT_DEFAULT = 3
BULLET_INDENT_OLD_DEFAULT = 2
BULLET_INDENT_MAX = 8
NOTE_NAME_HINT_DEFAULT = True
WORD_TAGS_DEFAULT = False
NOTE_LIST_ROWS = 5
TAB_STEP_PX = 24.0
_SELF_TEST = False

DEFAULT_BG = "#DDE5B5"
DEFAULT_FG = "#1C1915"
PREVIOUS_DEFAULT_BG = "#C4A15A"
LEGACY_BG = "#FFE566"
LEGACY_FG = "#000000"
BACKUP_KEEP = 7
DEFAULT_BACKUP_DAYS = 7
AUTO_BACKUP_PREFIX = "gstone-notes-auto-"
UNIT_NAME = "gstone.service"
OLD_UNIT_NAME = "graystone-sticky-notes.service"
DEFAULT_WIDTH = 420
DEFAULT_HEIGHT = 340
MIN_WIDTH = 400
MIN_HEIGHT = 220
SAVE_AFTER_MS = 800
GEOMETRY_AFTER_MS = 400
SAVED_LABEL_MS = 1400
POLL_MS = 2000
LINK_LIGHT = "#1248A8"
LINK_DARK = "#8EB4FF"
DEFAULT_FONT_SIZE = 13
MIN_FONT_SIZE = 8
MAX_FONT_SIZE = 72
WELCOME_BODY = """\
**Welcome to gStone**

*Sticky notes done better for your Linux desktop.*

**Getting started**
- **Ctrl+N** makes a new note
- Your notes save themselves as you type
- Close a note with **Ctrl+W**, and find it again in the **All** menu
- **Ctrl+Q** saves everything and quits

**Making text stand out**
- **Ctrl+B** for **bold**, **Ctrl+I** for *italic*, **Ctrl+U** for __underline__
- Try it: Ctrl+B **this is bold** Ctrl+B and now back to normal
- Type - then Space to start a bullet
- **Tab** to indent, **Shift+Tab** to go back

**Text size**
- **Ctrl+Plus** bigger, **Ctrl+Minus** smaller, **Ctrl+0** back to normal
- Or hold **Ctrl** and scroll

**Handy extras**
- Paste a screenshot with **Ctrl+V**, or drop a picture on a note
- **Ctrl+click** a web address to open it
- **Right-click** for more, including save as TXT or PDF

*Delete this note whenever you like. Happy noting!*
"""

NOTE_FONT = QFont()
NOTE_FONT.setFamilies(["Noto Sans", "Liberation Sans", "DejaVu Sans", "Sans Serif"])
NOTE_FONT.setPointSize(DEFAULT_FONT_SIZE)


def note_font(point_size: int | None = None) -> QFont:
    font = QFont(NOTE_FONT)
    font.setPointSize(clamp_int(point_size, DEFAULT_FONT_SIZE, MIN_FONT_SIZE, MAX_FONT_SIZE))
    return font

_COLOR_RE = re.compile(r"^#?[0-9A-Fa-f]{3}([0-9A-Fa-f]{3})?$")


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def rgb_of(color: str) -> tuple[int, int, int]:
    hex_color = normalize_color(color, DEFAULT_FG)
    return (
        int(hex_color[1:3], 16),
        int(hex_color[3:5], 16),
        int(hex_color[5:7], 16),
    )


def normalize_color(value: object, fallback: str) -> str:
    if not isinstance(value, str):
        return fallback
    text = value.strip()
    if not _COLOR_RE.fullmatch(text):
        return fallback
    if not text.startswith("#"):
        text = f"#{text}"
    if len(text) == 4:
        text = "#" + "".join(ch * 2 for ch in text[1:])
    return text.upper()


def _relative_luminance(color: QColor) -> float:
    def channel(value: int) -> float:
        scaled = value / 255.0
        if scaled <= 0.04045:
            return scaled / 12.92
        return ((scaled + 0.055) / 1.055) ** 2.4

    red, green, blue, _alpha = color.getRgb()
    return 0.2126 * channel(red) + 0.7152 * channel(green) + 0.0722 * channel(blue)


def _contrast_ratio(left: QColor, right: QColor) -> float:
    lighter = max(_relative_luminance(left), _relative_luminance(right))
    darker = min(_relative_luminance(left), _relative_luminance(right))
    return (lighter + 0.05) / (darker + 0.05)


def hint_grey(background: QColor) -> QColor:
    """A faded grey for the Note Name hint. Readable on the note, lighter than the text."""
    toward = QColor("#5C5952") if background.lightness() > 128 else QColor("#E6E2D8")
    mixed = QColor(background)
    for step in range(12, 78):
        amount = step / 100
        mixed = QColor(
            int(background.red() * (1 - amount) + toward.red() * amount),
            int(background.green() * (1 - amount) + toward.green() * amount),
            int(background.blue() * (1 - amount) + toward.blue() * amount),
        )
        if _contrast_ratio(mixed, background) >= 2.3:
            return mixed
    return mixed


def contrast_hex(color: str) -> str:
    red, green, blue = rgb_of(color)
    luminance = 0.299 * red + 0.587 * green + 0.114 * blue
    return "#000000" if luminance >= 150 else "#FFFFFF"


def as_bool(value: object) -> bool:
    if isinstance(value, str):
        return value.strip().lower() in {"1", "true", "yes", "on"}
    return bool(value)


def clamp_int(value: object, default: int, low: int, high: int) -> int:
    try:
        number = int(value)  # type: ignore[arg-type]
    except (TypeError, ValueError):
        return default
    return max(low, min(high, number))


def prepare_desktop_portal() -> str:
    """The desktop id the portal looks up. It matches the .desktop file.

    Inside an AppImage the file is usr/share/applications/gstone.desktop.
    That folder has to be on XDG_DATA_DIRS, or the portal says the app id
    was not found. A source install's menu file is sticky-notes.desktop.
    """
    appdir = os.environ.get("APPDIR", "").strip()
    if appdir:
        share = Path(appdir) / "usr" / "share"
        desktop = share / "applications" / "gstone.desktop"
        if desktop.is_file():
            prefix = str(share)
            current = [part for part in os.environ.get("XDG_DATA_DIRS", "").split(":") if part]
            if prefix not in current:
                tail = ":".join(current) if current else "/usr/local/share:/usr/share"
                os.environ["XDG_DATA_DIRS"] = prefix + ":" + tail
            return "gstone"
    menu = Path.home() / ".local" / "share" / "applications" / "sticky-notes.desktop"
    if menu.is_file():
        return "sticky-notes"
    return "gstone"


def bundled_library_problem(path: Path) -> str:
    """A bundled library that needs glibc newer than 2.35, or nothing."""
    readelf = shutil.which("readelf")
    objdump = shutil.which("objdump")
    if not readelf or not objdump or not path.is_file():
        return ""
    dynamic = subprocess.check_output([readelf, "-d", str(path)], text=True, stderr=subprocess.DEVNULL)
    if "RELR" in dynamic:
        return f"{path.name} uses RELR relocations"
    symbols = subprocess.check_output([objdump, "-T", str(path)], text=True, stderr=subprocess.DEVNULL)
    versions = re.findall(r"GLIBC_([0-9]+(?:\.[0-9]+)*)", symbols)

    def version_key(text: str) -> tuple[int, ...]:
        return tuple(int(part) for part in text.split("."))

    if versions and version_key(max(versions, key=version_key)) > version_key("2.35"):
        newest = max(versions, key=version_key)
        return f"{path.name} needs glibc {newest}"
    return ""


def prefer_x11_platform() -> None:
    """Use XWayland so a note can be put back where it was.

    Plasma Wayland does not let Qt read or set its own window position,
    so every note was stored at the corner of the primary screen.
    Leave QT_QPA_PLATFORM alone when it is already set. The self-test
    sets offscreen first and must stay there.
    """
    os.environ.setdefault("QT_QPA_PLATFORM", "xcb;wayland")


def pack_images(pngs: list[bytes]) -> bytes | None:
    """Pack PNG bytes into one value for the images column."""
    if not pngs:
        return None
    parts = [IMAGE_MAGIC, len(pngs).to_bytes(4, "big")]
    for png in pngs:
        parts.append(len(png).to_bytes(4, "big"))
        parts.append(png)
    return b"".join(parts)


def pack_image_items(items: list[tuple[str, bytes]]) -> bytes | None:
    """Pack (id, PNG bytes). The id is what the note text uses to place the picture."""
    if not items:
        return None
    parts = [IMAGE_MAGIC_V2, len(items).to_bytes(4, "big")]
    for pic_id, png in items:
        raw_id = pic_id.encode("ascii")
        if len(raw_id) != 8:
            return None
        parts.append(raw_id)
        parts.append(len(png).to_bytes(4, "big"))
        parts.append(png)
    return b"".join(parts)


def unpack_image_items(blob: object) -> list[tuple[str, bytes]]:
    """Return (id, PNG). An older value has an empty id and no place in the text."""
    if isinstance(blob, memoryview):
        blob = blob.tobytes()
    if not isinstance(blob, (bytes, bytearray)) or len(blob) < 8:
        return []
    raw = bytes(blob)
    magic = raw[:4]
    if magic not in {IMAGE_MAGIC, IMAGE_MAGIC_V2}:
        return []
    count = int.from_bytes(raw[4:8], "big")
    if count < 0 or count > IMAGE_MAX_COUNT:
        return []
    pictures: list[tuple[str, bytes]] = []
    pos = 8
    for _ in range(count):
        pic_id = ""
        if magic == IMAGE_MAGIC_V2:
            if pos + 8 > len(raw):
                return []
            pic_id = raw[pos : pos + 8].decode("ascii", "replace")
            pos += 8
            if not re.fullmatch(r"[0-9a-f]{8}", pic_id):
                return []
        if pos + 4 > len(raw):
            return []
        size = int.from_bytes(raw[pos : pos + 4], "big")
        pos += 4
        if size < 8 or pos + size > len(raw):
            return []
        pictures.append((pic_id, raw[pos : pos + size]))
        pos += size
    return pictures


def unpack_images(blob: object) -> list[bytes]:
    return [png for _pic_id, png in unpack_image_items(blob)]


def picture_mark(pic_id: str) -> str:
    return "{{gsnp:" + pic_id + "}}"


def place_picture_marks(body: str, pic_ids: list[str]) -> str:
    """Put pictures that have no place in the text at the end of the note."""
    marks = [picture_mark(pic_id) for pic_id in pic_ids if picture_mark(pic_id) not in body]
    if not marks:
        return body
    if body and not body.endswith("\n"):
        body += "\n"
    return body + "\n".join(marks)


def pictures_for_markup(pictures: dict[str, bytes], markup: str) -> list[tuple[str, bytes]]:
    items: list[tuple[str, bytes]] = []
    seen: set[str] = set()
    for pic_id in PICTURE_MARK_RE.findall(markup):
        if pic_id in seen or pic_id not in pictures:
            continue
        seen.add(pic_id)
        items.append((pic_id, pictures[pic_id]))
    return items


def png_from_qimage(image: QImage) -> tuple[bytes | None, str]:
    """Shrink a pasted picture and return PNG bytes, or a reason to refuse it."""
    if image.isNull():
        return None, "That clipboard has no picture."
    image = image.convertToFormat(QImage.Format.Format_RGBA8888)
    edge = max(image.width(), image.height())
    if edge > IMAGE_MAX_EDGE:
        image = image.scaled(
            IMAGE_MAX_EDGE,
            IMAGE_MAX_EDGE,
            Qt.AspectRatioMode.KeepAspectRatio,
            Qt.TransformationMode.SmoothTransformation,
        )
    buffer = QBuffer()
    buffer.open(QBuffer.OpenModeFlag.WriteOnly)
    if not image.save(buffer, "PNG"):
        return None, "That picture could not be saved."
    data = bytes(buffer.data())
    if len(data) > IMAGE_MAX_BYTES:
        return None, "That picture is still over 1 MB after shrinking."
    return data, ""


def picture_refusal(count: int, png_size: int) -> str:
    if count >= IMAGE_MAX_COUNT:
        return "This note already has 4 pictures."
    if png_size > IMAGE_MAX_BYTES:
        return "That picture is still over 1 MB after shrinking."
    return ""


_EXPORT_ILLEGAL = re.compile(r'[<>:"/\\|?*\x00-\x1f]')


def export_stem(body: str) -> str:
    """File name from the first line, without characters a save dialog rejects."""
    for line in body.split("\n"):
        _level, text, _bullet = parse_line(line)
        shown = line_plain(text).strip()
        shown = re.sub(r"\[attachment: ([^\]]+)\]", r"\1", shown).strip()
        if not shown:
            continue
        cleaned = _EXPORT_ILLEGAL.sub("", shown).strip(" .")
        if len(cleaned) > 80:
            cleaned = cleaned[:80].rstrip(" .")
        if cleaned:
            return cleaned
    return "note"


def attachment_name(name: str) -> str:
    cleaned = Path(name).name.strip() or "file"
    while len(cleaned.encode("utf-8")) > 240 and cleaned:
        cleaned = cleaned[:-1]
    return cleaned or "file"


def attachment_mark(file_id: str) -> str:
    return "{{gsn:" + file_id + "}}"


def new_attachment_id(taken: set[str]) -> str:
    while True:
        file_id = os.urandom(4).hex()
        if file_id not in taken:
            return file_id


def pack_attachments(items: list[tuple[str, str, bytes]]) -> bytes | None:
    """Pack (id, file name, bytes) into one value for the attachments column."""
    if not items:
        return None
    parts = [ATTACH_MAGIC_V2, len(items).to_bytes(4, "big")]
    for file_id, name, data in items:
        raw_id = file_id.encode("ascii")
        if len(raw_id) != 8:
            return None
        raw_name = attachment_name(name).encode("utf-8")
        parts.append(raw_id)
        parts.append(len(raw_name).to_bytes(4, "big"))
        parts.append(raw_name)
        parts.append(len(data).to_bytes(4, "big"))
        parts.append(data)
    return b"".join(parts)


def _read_sized(raw: bytes, pos: int, limit: int) -> tuple[bytes, int] | None:
    if pos + 4 > len(raw):
        return None
    size = int.from_bytes(raw[pos : pos + 4], "big")
    pos += 4
    if size < 0 or size > limit or pos + size > len(raw):
        return None
    return raw[pos : pos + size], pos + size


def unpack_attachments(blob: object) -> list[tuple[str, str, bytes]]:
    """Return (id, name, bytes). An older bar-style value has an empty id."""
    if isinstance(blob, memoryview):
        blob = blob.tobytes()
    if not isinstance(blob, (bytes, bytearray)) or len(blob) < 8:
        return []
    raw = bytes(blob)
    magic = raw[:4]
    if magic not in {ATTACH_MAGIC, ATTACH_MAGIC_V2}:
        return []
    count = int.from_bytes(raw[4:8], "big")
    if count < 0 or count > ATTACH_MAX_COUNT:
        return []
    items: list[tuple[str, str, bytes]] = []
    pos = 8
    for _ in range(count):
        file_id = ""
        if magic == ATTACH_MAGIC_V2:
            if pos + 8 > len(raw):
                return []
            file_id = raw[pos : pos + 8].decode("ascii", "replace")
            pos += 8
            if not re.fullmatch(r"[0-9a-f]{8}", file_id):
                return []
        name_part = _read_sized(raw, pos, 240)
        if name_part is None or not name_part[0]:
            return []
        name_raw, pos = name_part
        data_part = _read_sized(raw, pos, ATTACH_MAX_BYTES)
        if data_part is None:
            return []
        data, pos = data_part
        items.append((file_id, name_raw.decode("utf-8", "replace"), data))
    return items


def attachment_map(blob: object) -> dict[str, tuple[str, bytes]]:
    found: dict[str, tuple[str, bytes]] = {}
    for file_id, name, data in unpack_attachments(blob):
        if file_id:
            found[file_id] = (name, data)
    return found


def files_for_markup(files: dict[str, tuple[str, bytes]], markup: str) -> list[tuple[str, str, bytes]]:
    items: list[tuple[str, str, bytes]] = []
    seen: set[str] = set()
    for file_id in MARK_RE.findall(markup):
        if file_id in seen or file_id not in files:
            continue
        seen.add(file_id)
        name, data = files[file_id]
        items.append((file_id, name, data))
    return items


def place_legacy_marks(body: str, file_ids: list[str]) -> str:
    """Put bar-style files at the end of the note text."""
    marks = [attachment_mark(file_id) for file_id in file_ids if attachment_mark(file_id) not in body]
    if not marks:
        return body
    if body and not body.endswith("\n"):
        body += "\n"
    return body + "\n".join(marks)


def encode_attachment_clip(markup: str, items: list[tuple[str, str, bytes]]) -> bytes:
    raw_markup = markup.encode("utf-8")
    packed = pack_attachments(items) or b""
    return CLIP_MAGIC + len(raw_markup).to_bytes(4, "big") + raw_markup + packed


def decode_attachment_clip(blob: object) -> tuple[str, list[tuple[str, str, bytes]]]:
    if isinstance(blob, QByteArray):
        blob = bytes(blob)
    if not isinstance(blob, (bytes, bytearray)) or not bytes(blob).startswith(CLIP_MAGIC):
        return "", []
    raw = bytes(blob)
    if len(raw) < 8:
        return "", []
    size = int.from_bytes(raw[4:8], "big")
    if size < 0 or 8 + size > len(raw):
        return "", []
    markup = raw[8 : 8 + size].decode("utf-8", "replace")
    rest = raw[8 + size :]
    return markup, unpack_attachments(rest) if rest else []


def encode_note_clip(
    markup: str,
    items: list[tuple[str, str, bytes]],
    pictures: list[tuple[str, bytes]],
) -> bytes:
    """Clipboard value for a selection. Pictures are carried only when the selection has one."""
    if not pictures:
        return encode_attachment_clip(markup, items)
    raw_markup = markup.encode("utf-8")
    packed_files = pack_attachments(items) or b""
    packed_pics = pack_image_items(pictures) or b""
    return (
        b"GSNY"
        + len(raw_markup).to_bytes(4, "big")
        + raw_markup
        + len(packed_files).to_bytes(4, "big")
        + packed_files
        + packed_pics
    )


def decode_note_clip(blob: object) -> tuple[str, list[tuple[str, str, bytes]], list[tuple[str, bytes]]]:
    if isinstance(blob, QByteArray):
        blob = bytes(blob)
    raw = bytes(blob) if isinstance(blob, (bytes, bytearray)) else b""
    if raw.startswith(b"GSNY"):
        if len(raw) < 8:
            return "", [], []
        size = int.from_bytes(raw[4:8], "big")
        if size < 0 or 8 + size > len(raw):
            return "", [], []
        markup = raw[8 : 8 + size].decode("utf-8", "replace")
        rest = raw[8 + size :]
        if len(rest) < 4:
            return markup, [], []
        file_size = int.from_bytes(rest[:4], "big")
        if file_size < 0 or 4 + file_size > len(rest):
            return markup, [], []
        file_blob = rest[4 : 4 + file_size]
        picture_blob = rest[4 + file_size :]
        files = unpack_attachments(file_blob) if file_blob else []
        pictures = [(pic_id, png) for pic_id, png in unpack_image_items(picture_blob) if pic_id]
        return markup, files, pictures
    markup, files = decode_attachment_clip(raw)
    return markup, files, []


def attachment_refusal(name: str, size: int, count: int) -> str:
    suffix = Path(name).suffix.lower()
    if suffix not in {".txt", ".pdf"}:
        return "Only a TXT or PDF file can be attached."
    if size > ATTACH_MAX_BYTES:
        return f"{Path(name).name} is over 10 MB, so it was not attached."
    if count >= ATTACH_MAX_COUNT:
        return "This note already has 10 files. Remove one, then try again."
    return ""


def attachment_paths(mime: QMimeData) -> list[Path]:
    paths: list[Path] = []
    if not mime.hasUrls():
        return paths
    for url in mime.urls():
        if not url.isLocalFile():
            continue
        path = Path(url.toLocalFile())
        if path.is_file() and path.suffix.lower() in {".txt", ".pdf"}:
            paths.append(path)
    return paths


def image_file_paths(mime: QMimeData) -> list[Path]:
    """Local image files on a paste or drop. TXT and PDF stay attachments."""
    if not mime.hasUrls():
        return []
    supported = {
        bytes(fmt).decode("ascii", "ignore").lower()
        for fmt in QImageReader.supportedImageFormats()
    }
    paths: list[Path] = []
    for url in mime.urls():
        if not url.isLocalFile():
            continue
        path = Path(url.toLocalFile())
        suffix = path.suffix.lower().lstrip(".")
        if suffix in supported and suffix not in {"txt", "pdf"} and path.is_file():
            paths.append(path)
    return paths


def _qimage_of(value: object) -> QImage | None:
    if isinstance(value, QImage):
        image = value
    elif isinstance(value, QPixmap):
        image = value.toImage()
    else:
        return None
    if image.isNull():
        return None
    return image.copy()


def qimage_from_mime(mime: QMimeData) -> QImage | None:
    """Pixels from a clipboard or drop.

    A screenshot is often only image/png. Qt's hasImage() is false for that
    until something else adds the private application/x-qt-image flag, and
    imageData() can come back as a QPixmap. Either one used to skip the paste.
    """
    if mime.hasImage():
        image = _qimage_of(mime.imageData())
        if image is not None:
            return image
    for fmt in mime.formats():
        if not fmt.lower().startswith("image/"):
            continue
        raw = bytes(mime.data(fmt))
        if len(raw) < 8:
            continue
        image = QImage()
        if image.loadFromData(raw) and not image.isNull():
            return image
    return None


def mime_has_picture(mime: QMimeData) -> bool:
    if mime.hasImage():
        return True
    for fmt in mime.formats():
        if fmt.lower().startswith("image/"):
            return True
    return bool(image_file_paths(mime))


_OPENED_TEMP_DIRS: list[Path] = []


def write_attachment_temp(name: str, data: bytes) -> Path:
    folder = Path(tempfile.mkdtemp(prefix="gstone-note-"))
    path = folder / attachment_name(name)
    suffix = path.suffix.lower()
    if suffix not in {".txt", ".pdf"}:
        path = path.with_suffix(".txt")
    path.write_bytes(data)
    _OPENED_TEMP_DIRS.append(folder)
    return path


def cleanup_opened_temps() -> None:
    """Remove copies made so a file could be opened. The note itself is not touched."""
    while _OPENED_TEMP_DIRS:
        folder = _OPENED_TEMP_DIRS.pop()
        shutil.rmtree(folder, ignore_errors=True)


def open_attachment_file(path: Path, opener=None) -> bool:
    """Open a local TXT or PDF with the system default, not the portal chooser.

    QDesktopServices uses the desktop portal when it is running, and on KDE
    that asks which application to use even when Document Viewer is the
    default. Skipping the portal for this one call lets xdg-open use the
    default. If nothing handles the type, the portal-free open still shows
    the system chooser, which is what we want. A false return means nothing
    could open it.
    """
    suffix = path.suffix.lower()
    if suffix not in {".txt", ".pdf"}:
        return False
    url = QUrl.fromLocalFile(str(path))
    previous = os.environ.get("QT_NO_XDG_DESKTOP_PORTAL")
    os.environ["QT_NO_XDG_DESKTOP_PORTAL"] = "1"
    try:
        open_url = QDesktopServices.openUrl if opener is None else opener
        return bool(open_url(url))
    finally:
        if previous is None:
            os.environ.pop("QT_NO_XDG_DESKTOP_PORTAL", None)
        else:
            os.environ["QT_NO_XDG_DESKTOP_PORTAL"] = previous


def write_note_txt(text: str, path: Path) -> None:
    path.write_text(text, encoding="utf-8")


def write_note_pdf(document: QTextDocument, path: Path) -> None:
    """Print the note. Pictures are handed across because print uses a copy."""
    if document.textWidth() <= 0:
        document.setTextWidth(480)
    store = getattr(document, "_gsn_pictures", None)
    borrowed: list[str] = []
    if isinstance(store, dict):
        for pic_id, image in store.items():
            if isinstance(image, QImage) and not image.isNull():
                _EXPORT_PICTURES[pic_id] = image
                borrowed.append(pic_id)
    try:
        writer = QPdfWriter(str(path))
        writer.setPageSize(QPageSize(QPageSize.PageSizeId.A4))
        writer.setResolution(144)
        document.print_(writer)
    finally:
        for pic_id in borrowed:
            _EXPORT_PICTURES.pop(pic_id, None)


def backup_saved_text(dest: Path) -> str:
    """The Backup saved box. A folder inside home is shown as ~/..."""
    return (
        f"Saved a backup here:\n{display_path(dest)}\n\n"
        f"It includes your notes and settings, and it is safe to copy "
        f"while {APP_TITLE} is open."
    )


def restore_prompt_text(src: Path) -> str:
    """The question before Restore replaces the notes on screen."""
    return f"{display_path(src)}\n\nA safety copy of the current notes is written first."


def restore_done_text(src: Path, safety: Path) -> str:
    """The Notes restored box."""
    return f"Restored notes from:\n{display_path(src)}\n\nSafety copy:\n{display_path(safety)}"


def restore_failed_text(notes: Path, err: BaseException, safety: Path) -> str:
    """Restore failed and the old notes file is still open."""
    return (
        "The notes were not replaced. Notes are still saved in:\n"
        f"{display_path(notes)}\n\n{err}\n\nSafety copy:\n{display_path(safety)}"
    )


def display_path(path: Path) -> str:
    """Show a path from the home folder as ~/..., with no user name."""
    try:
        resolved = path.expanduser().resolve()
    except OSError:
        resolved = path.expanduser()
    home = Path.home()
    try:
        relative = resolved.relative_to(home)
    except ValueError:
        return str(resolved)
    text = relative.as_posix()
    if text == ".":
        return "~"
    return "~/" + text


def display_configured_path(path: Path | str, home: Path | None = None) -> str:
    """Show a path as it was set. A link such as Documents is not followed."""
    home = Path.home() if home is None else home
    text = str(path).strip().replace("\\", "/")
    if not text:
        return ""
    if text == "~" or text.startswith("~/"):
        return text
    expanded = Path(text).expanduser()
    if not expanded.is_absolute():
        expanded = home / expanded
    try:
        relative = expanded.relative_to(home)
    except ValueError:
        return expanded.as_posix()
    shown = relative.as_posix()
    if shown == ".":
        return "~"
    return "~/" + shown


def settings_path(path: Path | str) -> str:
    """Store a settings folder as ~/... when it sits inside the home folder."""
    return display_configured_path(path)


def _point_on_a_screen(x: int, y: int) -> bool:
    for screen in QApplication.screens():
        if screen.availableGeometry().contains(QPoint(int(x), int(y))):
            return True
    return False


OPEN_FAIL_TEXT = (
    "No app found to open this file. Use right-click > Save as to save it, then open it with any reader."
)


def note_typing_format(point_size: int | None = None) -> QTextCharFormat:
    """Plain note text. Used after a file chip so the next words match the note."""
    font = note_font(point_size)
    fmt = QTextCharFormat()
    fmt.setFont(font)
    fmt.setFontPointSize(font.pointSize())
    fmt.setFontItalic(False)
    fmt.setFontWeight(QFont.Weight.Normal)
    fmt.setFontUnderline(False)
    fmt.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignBaseline)
    fmt.setAnchor(False)
    fmt.setAnchorHref("")
    fmt.setObjectType(QTextFormat.ObjectTypes.NoObject)
    fmt.clearProperty(PROP_ATTACH_ID)
    fmt.clearProperty(PROP_ATTACH_NAME)
    fmt.clearProperty(PROP_PICTURE_ID)
    return fmt


def plain_char_format() -> QTextCharFormat:
    fmt = QTextCharFormat()
    fmt.setFontItalic(False)
    fmt.setFontWeight(QFont.Weight.Normal)
    return fmt


def styled_char_format(italic: bool, bold: bool) -> QTextCharFormat:
    fmt = QTextCharFormat()
    fmt.setFontItalic(italic)
    fmt.setFontWeight(QFont.Weight.Bold if bold else QFont.Weight.Normal)
    return fmt


def chip_char_format(file_id: str, name: str, point_size: int | None = None) -> QTextCharFormat:
    fmt = note_typing_format(point_size)
    fmt.setObjectType(ATTACH_OBJECT)
    fmt.setProperty(PROP_ATTACH_ID, file_id)
    fmt.setProperty(PROP_ATTACH_NAME, name)
    fmt.setAnchor(False)
    fmt.setAnchorHref("")
    fmt.setFontUnderline(False)
    fmt.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignBaseline)
    return fmt


def picture_char_format(pic_id: str, point_size: int | None = None) -> QTextCharFormat:
    fmt = note_typing_format(point_size)
    fmt.setObjectType(PICTURE_OBJECT)
    fmt.setProperty(PROP_PICTURE_ID, pic_id)
    fmt.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignBaseline)
    return fmt


def picture_identity(fmt: QTextCharFormat) -> str | None:
    if fmt.objectType() != PICTURE_OBJECT:
        return None
    pic_id = str(fmt.property(PROP_PICTURE_ID) or "")
    if not re.fullmatch(r"[0-9a-f]{8}", pic_id):
        return None
    return pic_id


def chip_identity(fmt: QTextCharFormat) -> tuple[str, str] | None:
    if fmt.objectType() != ATTACH_OBJECT:
        return None
    file_id = str(fmt.property(PROP_ATTACH_ID) or "")
    if not re.fullmatch(r"[0-9a-f]{8}", file_id):
        return None
    name = str(fmt.property(PROP_ATTACH_NAME) or "file")
    return file_id, name or "file"


class AttachmentChipObject(QPyTextObject):
    """Draws a file name in the text so it scrolls with the note."""

    def intrinsicSize(self, doc, _pos, fmt):  # noqa: N802 - Qt override
        char = QTextCharFormat(fmt)
        name = str(char.property(PROP_ATTACH_NAME) or "file")
        font = char.font()
        metrics = QFontMetrics(font if font.pointSize() > 0 else doc.defaultFont())
        label = metrics.elidedText(name, Qt.TextElideMode.ElideMiddle, 320)
        # Same height as the surrounding text, so the line and the baseline stay put.
        return QSizeF(metrics.horizontalAdvance(label) + 16, metrics.height())

    def drawObject(self, painter, rect, doc, _pos, fmt) -> None:  # noqa: N802
        char = QTextCharFormat(fmt)
        name = str(char.property(PROP_ATTACH_NAME) or "file")
        font = char.font()
        if font.pointSize() <= 0:
            font = doc.defaultFont()
        metrics = QFontMetrics(font)
        label = metrics.elidedText(name, Qt.TextElideMode.ElideMiddle, max(20, int(rect.width()) - 12))
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setPen(QPen(QColor("#1248A8")))
        painter.setBrush(QColor(255, 255, 255, 150))
        painter.drawRoundedRect(rect.adjusted(1, 1, -1, -1), 6, 6)
        painter.setFont(font)
        painter.drawText(rect, Qt.AlignmentFlag.AlignCenter, label)
        painter.restore()


def picture_qimage(document: QTextDocument, fmt: QTextFormat) -> QImage | None:
    pic_id = picture_identity(QTextCharFormat(fmt))
    if pic_id is None:
        return None
    store = getattr(document, "_gsn_pictures", None)
    image = store.get(pic_id) if isinstance(store, dict) else None
    if not isinstance(image, QImage) or image.isNull():
        image = _EXPORT_PICTURES.get(pic_id)
    if not isinstance(image, QImage) or image.isNull():
        return None
    return image


def picture_display_size(image: QImage, document: QTextDocument, pos: int) -> QSizeF:
    """Fit the picture to the line and keep the height the layout must reserve."""
    page = document.textWidth()
    if page <= 0:
        page = float(DEFAULT_WIDTH)
    block = document.findBlock(max(0, pos))
    indent = block.blockFormat().indent() if block.isValid() else 0
    available = page - (2 * document.documentMargin()) - (indent * document.indentWidth())
    # A picture as wide as the line makes Qt lay the line out again forever.
    available = max(80.0, available - 8.0)
    width = min(float(image.width()), available)
    if image.width() <= 0:
        return QSizeF(available, 40.0)
    height = image.height() * width / float(image.width())
    return QSizeF(width, max(1.0, height))


class PictureObject(QPyTextObject):
    """Draws a picture in the text and reserves its full height."""

    def intrinsicSize(self, doc, pos, fmt):  # noqa: N802 - Qt override
        image = picture_qimage(doc, fmt)
        if image is None:
            return QSizeF(80.0, 40.0)
        return picture_display_size(image, doc, int(pos))

    def drawObject(self, painter, rect, doc, _pos, fmt) -> None:  # noqa: N802
        image = picture_qimage(doc, fmt)
        if image is None:
            return
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        painter.drawImage(rect, image)
        painter.restore()


_CHIP_HANDLERS: list[AttachmentChipObject] = []
_PICTURE_HANDLERS: list[PictureObject] = []
# print_() draws a copy of the document, which does not keep the picture store.
_EXPORT_PICTURES: dict[str, QImage] = {}


def ensure_attachment_handler(document: QTextDocument) -> None:
    handler = getattr(document, "_gsn_chip_handler", None)
    if handler is None:
        # Keep the handler alive for the whole process. A document must not
        # own it: destroying the document first was crashing on quit.
        handler = AttachmentChipObject()
        _CHIP_HANDLERS.append(handler)
        document._gsn_chip_handler = handler  # noqa: SLF001 - one handler per document
    document.documentLayout().registerHandler(ATTACH_OBJECT, handler)


def ensure_picture_handler(document: QTextDocument) -> None:
    handler = getattr(document, "_gsn_picture_handler", None)
    if handler is None:
        handler = PictureObject()
        _PICTURE_HANDLERS.append(handler)
        document._gsn_picture_handler = handler  # noqa: SLF001 - one handler per document
    document.documentLayout().registerHandler(PICTURE_OBJECT, handler)


def split_object_pieces(text: str, names: dict[str, str], picture_ids: set[str]):
    """Yield text, chip ids, and picture ids. An unknown token stays as typed text."""
    pos = 0
    found = False
    for match in _OBJECT_RE.finditer(text):
        kind_flag, obj_id = match.group(1), match.group(2)
        if kind_flag == "p":
            if obj_id not in picture_ids:
                continue
            kind = "picture"
        else:
            if obj_id not in names:
                continue
            kind = "chip"
        found = True
        if match.start() > pos:
            yield "text", text[pos : match.start()]
        yield kind, obj_id
        pos = match.end()
    if not found:
        yield "text", text
        return
    if pos < len(text):
        yield "text", text[pos:]


def write_line_content(
    cursor: QTextCursor,
    text: str,
    names: dict[str, str],
    point_size: int | None = None,
) -> None:
    plain = note_typing_format(point_size)
    cursor.setCharFormat(plain)
    picture_ids = set(getattr(cursor.document(), "_gsn_pictures", {}) or {})
    for kind, value in split_object_pieces(text, names, picture_ids):
        if kind == "chip":
            cursor.insertText(OBJECT_CHAR, chip_char_format(value, names.get(value, "file"), point_size))
            cursor.setCharFormat(plain)
            continue
        if kind == "picture":
            cursor.insertText(OBJECT_CHAR, picture_char_format(value, point_size))
            cursor.setCharFormat(plain)
            continue
        font = note_font(point_size)
        for chunk, italic, bold, underline in parse_inline(value):
            fmt = QTextCharFormat()
            fmt.setFont(font)
            fmt.setFontPointSize(font.pointSize())
            fmt.setFontItalic(italic)
            fmt.setFontWeight(QFont.Weight.Bold if bold else QFont.Weight.Normal)
            fmt.setFontUnderline(underline)
            fmt.setVerticalAlignment(QTextCharFormat.VerticalAlignment.AlignBaseline)
            fmt.setAnchor(False)
            fmt.setObjectType(QTextFormat.ObjectTypes.NoObject)
            cursor.insertText(chunk, fmt)
        cursor.setCharFormat(plain)


def insert_markup(
    cursor: QTextCursor,
    markup: str,
    names: dict[str, str],
    point_size: int | None = None,
) -> None:
    lines = markup.split("\n") if markup else [""]
    cursor.beginEditBlock()
    try:
        for index, line in enumerate(lines):
            if index:
                cursor.insertBlock()
            level, text, bullet = parse_line(line)
            if level or bullet:
                _apply_block_style(cursor, level, bullet, point_size)
            write_line_content(cursor, text, names, point_size)
    finally:
        cursor.endEditBlock()


def document_plain(document: QTextDocument) -> str:
    """Visible text. A file chip is written as [attachment: name]."""
    lines: list[str] = []
    block = document.begin()
    while block.isValid():
        parts: list[str] = []
        iterator = block.begin()
        while not iterator.atEnd():
            fragment = iterator.fragment()
            identity = chip_identity(fragment.charFormat())
            if identity is not None:
                parts.append(f"[attachment: {identity[1]}]")
            elif picture_identity(fragment.charFormat()) is not None:
                parts.append("[picture]")
            else:
                parts.append(fragment.text().replace(OBJECT_CHAR, "").replace("\u2029", ""))
            iterator += 1
        lines.append("".join(parts).replace("\u2028", "\n"))
        block = block.next()
    return "\n".join(lines)


def chip_ids_in_document(document: QTextDocument) -> list[str]:
    found: list[str] = []
    block = document.begin()
    while block.isValid():
        iterator = block.begin()
        while not iterator.atEnd():
            identity = chip_identity(iterator.fragment().charFormat())
            if identity is not None:
                found.append(identity[0])
            iterator += 1
        block = block.next()
    return found


def picture_ids_in_document(document: QTextDocument) -> list[str]:
    found: list[str] = []
    block = document.begin()
    while block.isValid():
        iterator = block.begin()
        while not iterator.atEnd():
            pic_id = picture_identity(iterator.fragment().charFormat())
            if pic_id is not None:
                found.append(pic_id)
            iterator += 1
        block = block.next()
    return found


def autostart_method(desktop: str) -> str:
    """xdg for desktops that read ~/.config/autostart. Other desktops get no login switch."""
    names = {part.strip() for part in desktop.split(":") if part.strip()}
    if names & XDG_AUTOSTART_DESKTOPS:
        return "xdg"
    return ""


def _unit_paths(home: Path) -> tuple[Path, Path]:
    base = home / ".config" / "systemd" / "user"
    return base / UNIT_NAME, base / OLD_UNIT_NAME


def _unit_is_ours(path: Path) -> bool:
    """True when this unit file is one the app wrote."""
    if not path.is_file():
        return False
    try:
        text = path.read_text(encoding="utf-8", errors="replace").casefold()
    except OSError:
        return False
    return any(mark in text for mark in ("sticky_notes.py", "gstone", "graystone", ".appimage"))


def remove_old_login_units(home: Path) -> None:
    """Remove a systemd login unit this app wrote. Any other unit stays."""
    for path in _unit_paths(home):
        if _unit_is_ours(path):
            path.unlink()


def login_start_enabled(home: Path, method: str) -> bool:
    if method != "xdg":
        return False
    return (home / ".config" / "autostart" / "sticky-notes.desktop").is_file()


def set_login_start(home: Path, enabled: bool, method: str, desktop_text: str) -> None:
    """Write the autostart file on desktops that read it, and drop an old unit."""
    desktop = home / ".config" / "autostart" / "sticky-notes.desktop"
    remove_old_login_units(home)
    if method != "xdg":
        return
    if enabled:
        desktop.parent.mkdir(parents=True, exist_ok=True)
        desktop.write_text(desktop_text, encoding="utf-8")
    elif desktop.is_file():
        desktop.unlink()


def python_executable() -> str:
    """GSTONE_PYTHON when it is set, otherwise the Python that is running this file."""
    chosen = os.environ.get("GSTONE_PYTHON", "").strip()
    return chosen or sys.executable or "python3"


def launcher_desktop_text() -> str:
    """Autostart entry. An AppImage launch uses APPIMAGE. A source launch uses Python."""
    appimage = os.environ.get("APPIMAGE", "").strip()
    if appimage:
        command = f'"{appimage}"'
    else:
        script = APP_DIR / "sticky_notes.py"
        command = (
            'env PYTHONDONTWRITEBYTECODE=1 QT_QPA_PLATFORM="xcb;wayland" '
            f'{python_executable()} "{script}"'
        )
    return (
        "[Desktop Entry]\n"
        "Version=1.0\n"
        "Type=Application\n"
        "Name=gStone Sticky Notes\n"
        "Comment=Desktop notes stored on this computer\n"
        f"Exec={command}\n"
        "Icon=gstone\n"
        "Terminal=false\n"
        "Categories=Utility;\n"
        "StartupNotify=true\n"
        "StartupWMClass=gstone\n"
    )


_SYNC_MARKERS = (
    "kdrive",
    "nextcloud",
    "dropbox",
    "onedrive",
    "pcloud",
    "google drive",
    "googledrive",
    "syncthing",
)


class StartupStopped(Exception):
    """The user chose Quit before the notes opened."""


@dataclass
class OpenedBackup:
    database: Path
    config: bytes | None
    _tempdir: tempfile.TemporaryDirectory[str] | None = None

    def close(self) -> None:
        if self._tempdir is not None:
            self._tempdir.cleanup()
            self._tempdir = None


def xdg_home(env_name: str, default: Path) -> Path:
    """An absolute XDG directory, or the default when the variable is unset or relative."""
    raw = os.environ.get(env_name, "").strip()
    if not raw:
        return default
    path = Path(raw).expanduser()
    if not path.is_absolute():
        return default
    return path


def documents_dir() -> Path:
    """The user's Documents folder, from xdg-user-dir when it is available."""
    try:
        result = subprocess.run(
            ["xdg-user-dir", "DOCUMENTS"],
            check=False,
            capture_output=True,
            text=True,
            timeout=5,
        )
    except (FileNotFoundError, OSError, subprocess.TimeoutExpired):
        result = None
    if result is not None and result.returncode == 0:
        raw = (result.stdout or "").strip()
        if raw:
            path = Path(raw)
            # xdg-user-dir returns the home folder when Documents is not set.
            if path != Path.home():
                return path
    return Path.home() / "Documents"


def default_notes_dir() -> Path:
    return xdg_home("XDG_DATA_HOME", Path.home() / ".local" / "share") / "gstone"


def default_backup_dir() -> Path:
    return documents_dir() / "GStone Backups"


def old_backup_dir() -> Path:
    """The backup folder name from before the GStone spelling."""
    return documents_dir() / "Gstone Backups"


def configured_backup_dir() -> Path:
    """Backup folder from this computer's settings, or the usual folder."""
    cfg = read_config()
    if not cfg or cfg.get("_broken"):
        return default_backup_dir()
    raw = str(cfg.get("backup_dir", "")).strip()
    if not raw:
        return default_backup_dir()
    return Path(raw).expanduser()


def config_path() -> Path:
    return xdg_home("XDG_CONFIG_HOME", Path.home() / ".config") / "gstone" / "config"


def notes_db_path(notes_dir: Path) -> Path:
    return notes_dir / "database" / "notes.db"


def notes_lock_path(notes_dir: Path) -> Path:
    return notes_dir / "database" / ".app.lock"


def notes_dir_of(db_path: Path) -> Path:
    if db_path.parent.name == "database":
        return db_path.parent.parent
    return db_path.parent


def configured_db_path() -> Path:
    """Notes file from the config, or the default folder. Does not create anything."""
    cfg = read_config()
    if cfg and not cfg.get("_broken") and str(cfg.get("notes_dir", "")).strip():
        return notes_db_path(Path(str(cfg["notes_dir"])).expanduser())
    return notes_db_path(default_notes_dir())


CONFIG_INTRO = """\
# gStone settings.
# This file remembers where your notes and backups are kept, and a few choices you can change.
# Lines starting with # are notes. gStone leaves them as you wrote them.
# Change a value, save the file, and restart gStone.
"""

CONFIG_OPTION_ORDER = (
    "notes_dir",
    "backup_dir",
    "backup_every_days",
    "bullet_indent",
    "note_name_hint",
    "word_tags",
)

CONFIG_OPTION_COMMENTS = {
    "notes_dir": (
        "# Where your notes are kept on this computer. Keep this folder out of a synced drive.\n"
        "# Default: ~/.local/share/gstone\n"
        "# Example: notes_dir = ~/.local/share/gstone\n"
    ),
    "backup_dir": (
        "# Where backups are kept. A synced folder such as Documents is fine.\n"
        "# Default: ~/Documents/GStone Backups\n"
        "# Example: backup_dir = ~/Documents/GStone Backups\n"
    ),
    "backup_every_days": (
        "# Days between automatic backups. A whole number from 1 to 7. Default 7.\n"
        "# Example: backup_every_days = 7\n"
    ),
    "bullet_indent": (
        "# Spaces before each bullet. 0 = no indent, 3 = default, up to 8.\n"
        "# Example: bullet_indent = 0\n"
    ),
    "note_name_hint": (
        "# Faded Note Name on the first line of a new note. true or false. Default true.\n"
        "# Example: note_name_hint = false\n"
    ),
    "word_tags": (
        "# Tag a note whose first line is Name: text, such as Word: hello. true or false. Default false.\n"
        "# Example: word_tags = false\n"
    ),
}


def _config_default_text(key: str) -> str:
    if key == "notes_dir":
        return settings_path(default_notes_dir())
    if key == "backup_dir":
        return settings_path(default_backup_dir())
    if key == "backup_every_days":
        return str(DEFAULT_BACKUP_DAYS)
    if key == "bullet_indent":
        return str(BULLET_INDENT_DEFAULT)
    if key == "note_name_hint":
        return "true" if NOTE_NAME_HINT_DEFAULT else "false"
    if key == "word_tags":
        return "true" if WORD_TAGS_DEFAULT else "false"
    return ""


def _scalar_to_config(value: object) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, float) and value == int(value):
        return str(int(value))
    return str(value).strip()


def _assignment_pattern(key: str) -> re.Pattern[str]:
    return re.compile(rf"^[ \t]*{re.escape(key)}[ \t]*=[ \t]*.*$", re.MULTILINE)


def render_config(values: dict[str, str]) -> str:
    """A full commented file. Used for a new file, and when an old JSON file is migrated."""
    parts = [CONFIG_INTRO.rstrip("\n"), ""]
    written: set[str] = set()
    for key in CONFIG_OPTION_ORDER:
        if key not in values and key == "backup_every_days":
            continue
        value = values[key] if key in values else _config_default_text(key)
        parts.append(CONFIG_OPTION_COMMENTS[key].rstrip("\n"))
        parts.append(f"{key} = {value}")
        parts.append("")
        written.add(key)
    for key, value in values.items():
        if key in written or not isinstance(key, str) or key.startswith("_"):
            continue
        parts.append(f"{key} = {value}")
        parts.append("")
    return "\n".join(parts).rstrip() + "\n"


def _atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if not text.endswith("\n"):
        text += "\n"
    fd, tmp_name = tempfile.mkstemp(prefix=".config-", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _parse_config_text(text: str) -> dict[str, str]:
    """Read a comment-style file. A section header is added in memory so configparser can parse it."""
    parser = configparser.ConfigParser(interpolation=None, strict=False)
    parser.optionxform = str
    parser.read_string("[gstone]\n" + text)
    values: dict[str, str] = {}
    for section in parser.sections():
        for key, value in parser.items(section):
            values[key] = value
    return values


def _json_config_values(data: dict) -> dict[str, str]:
    stored: dict[str, str] = {}
    for key, value in data.items():
        if not isinstance(key, str) or key == "_broken" or key.startswith("_help_"):
            continue
        if key in {"notes_dir", "backup_dir"}:
            stored[key] = settings_path(_scalar_to_config(value))
            continue
        if key == "bullet_indent" and (
            value == BULLET_INDENT_OLD_DEFAULT
            or (isinstance(value, str) and value.strip() == str(BULLET_INDENT_OLD_DEFAULT))
        ):
            stored[key] = str(BULLET_INDENT_DEFAULT)
            continue
        stored[key] = _scalar_to_config(value)
    return stored


def _migrate_json_config(path: Path, data: dict) -> None:
    """Turn an old JSON settings file into the commented file, and keep the JSON aside."""
    text = render_config(_json_config_values(data))
    bak = path.with_name("config.json.bak")
    if bak.exists():
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        bak = path.with_name(f"config.json.bak-{stamp}")
        if bak.exists():
            bak = path.with_name(f"config.json.bak-{stamp}-{os.getpid()}")
    fd, tmp_name = tempfile.mkstemp(prefix=".config-", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(path, bak)
        try:
            os.replace(tmp_name, path)
        except Exception:
            os.replace(bak, path)
            raise
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def read_config() -> dict | None:
    """The config dict, None when there is no file, or {'_broken': True} when it cannot be read."""
    path = config_path()
    if not path.is_file():
        return None
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        return {"_broken": True}
    if not text.strip():
        return {"_broken": True}
    if text.lstrip().startswith("{"):
        try:
            data = json.loads(text)
        except json.JSONDecodeError:
            return {"_broken": True}
        if not isinstance(data, dict) or not str(data.get("notes_dir", "")).strip():
            return {"_broken": True}
        try:
            _migrate_json_config(path, data)
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            return {"_broken": True}
    try:
        values = _parse_config_text(text)
    except configparser.Error:
        return {"_broken": True}
    if not str(values.get("notes_dir", "")).strip():
        return {"_broken": True}
    return values


def bullet_indent_value(value: object) -> int:
    """A whole number from 0 to 8. Anything else uses the default."""
    if isinstance(value, bool):
        return BULLET_INDENT_DEFAULT
    if isinstance(value, str):
        text = value.strip()
        if not re.fullmatch(r"[0-9]+", text):
            return BULLET_INDENT_DEFAULT
        value = int(text)
    if not isinstance(value, int):
        return BULLET_INDENT_DEFAULT
    if value < 0 or value > BULLET_INDENT_MAX:
        return BULLET_INDENT_DEFAULT
    return value


def note_name_hint_value(value: object) -> bool:
    """True or false. Anything else uses the default, which is on."""
    if isinstance(value, bool):
        return value
    if isinstance(value, str):
        text = value.strip().lower()
        if text in {"1", "true", "yes", "on"}:
            return True
        if text in {"0", "false", "no", "off"}:
            return False
    return NOTE_NAME_HINT_DEFAULT


def configured_bullet_indent() -> int:
    cfg = read_config()
    if not cfg or cfg.get("_broken") or "bullet_indent" not in cfg:
        return BULLET_INDENT_DEFAULT
    return bullet_indent_value(cfg.get("bullet_indent"))


def configured_note_name_hint() -> bool:
    cfg = read_config()
    if not cfg or cfg.get("_broken") or "note_name_hint" not in cfg:
        return NOTE_NAME_HINT_DEFAULT
    return note_name_hint_value(cfg.get("note_name_hint"))


def word_tags_value(value: object) -> bool:
    """True or false. Anything else uses the default, which is off."""
    if isinstance(value, bool):
        return value
    if isinstance(value, str):
        text = value.strip().lower()
        if text in {"1", "true", "yes", "on"}:
            return True
        if text in {"0", "false", "no", "off"}:
            return False
    return WORD_TAGS_DEFAULT


def configured_word_tags() -> bool:
    cfg = read_config()
    if not cfg or cfg.get("_broken") or "word_tags" not in cfg:
        return WORD_TAGS_DEFAULT
    return word_tags_value(cfg.get("word_tags"))


def _upsert_config_line(text: str, key: str, value: str) -> str:
    """Replace one setting, or append it with its comments. Every other line stays."""
    line = f"{key} = {value}"
    pattern = _assignment_pattern(key)
    if pattern.search(text):
        return pattern.sub(lambda _match: line, text, count=1)
    if text and not text.endswith("\n"):
        text += "\n"
    if text and not text.endswith("\n\n"):
        text += "\n"
    comment = CONFIG_OPTION_COMMENTS.get(key, "")
    return text + comment + line + "\n"


def set_config_values(updates: dict[str, str]) -> None:
    """Change these settings in place. A missing file is written in full, with comments."""
    path = config_path()
    if not path.is_file():
        values = {key: _config_default_text(key) for key in CONFIG_OPTION_ORDER}
        values.update(updates)
        _atomic_write_text(path, render_config(values))
        return
    text = path.read_text(encoding="utf-8")
    if text.lstrip().startswith("{"):
        read_config()
        text = path.read_text(encoding="utf-8")
    for key, value in updates.items():
        text = _upsert_config_line(text, key, value)
    _atomic_write_text(path, text)


def write_config(notes_dir: Path, backup_dir: Path) -> None:
    """Remember the notes folders. An existing file keeps its comments and other values."""
    path = config_path()
    if not path.is_file():
        _atomic_write_text(
            path,
            render_config(
                {
                    "notes_dir": settings_path(notes_dir),
                    "backup_dir": settings_path(backup_dir),
                    "backup_every_days": str(DEFAULT_BACKUP_DAYS),
                    "bullet_indent": str(BULLET_INDENT_DEFAULT),
                    "note_name_hint": "true" if NOTE_NAME_HINT_DEFAULT else "false",
                }
            ),
        )
        return
    set_config_values({"notes_dir": settings_path(notes_dir), "backup_dir": settings_path(backup_dir)})
    ensure_config_defaults()


def ensure_config_defaults() -> None:
    """Append known settings that are missing. Comments and values already there stay."""
    path = config_path()
    if not path.is_file():
        return
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        return
    if text.lstrip().startswith("{"):
        read_config()
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            return
    original = text
    for key in CONFIG_OPTION_ORDER:
        if key == "backup_every_days":
            continue
        if _assignment_pattern(key).search(text):
            continue
        text = _upsert_config_line(text, key, _config_default_text(key))
    if text != original:
        _atomic_write_text(path, text)
    normalize_settings_paths()


def normalize_settings_paths() -> None:
    """Rewrite a home path in the settings file as ~/... Other lines stay."""
    path = config_path()
    if not path.is_file():
        return
    cfg = read_config()
    if not cfg or cfg.get("_broken"):
        return
    updates: dict[str, str] = {}
    for key in ("notes_dir", "backup_dir"):
        raw = str(cfg.get(key, "")).strip()
        if not raw:
            continue
        shown = settings_path(raw)
        if shown != raw:
            updates[key] = shown
    if updates:
        set_config_values(updates)


def sync_backup_interval(db: "Database") -> None:
    """Use the interval in the settings file. If that line is missing, keep the saved one."""
    path = config_path()
    if not path.is_file():
        return
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        return
    if text.lstrip().startswith("{"):
        read_config()
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            return
    if not _assignment_pattern("backup_every_days").search(text):
        updated = _upsert_config_line(text, "backup_every_days", str(db.backup_every_days()))
        _atomic_write_text(path, updated)
        return
    cfg = read_config()
    if not cfg or cfg.get("_broken") or "backup_every_days" not in cfg:
        return
    days = str(clamp_backup_days(cfg.get("backup_every_days")))
    if db.meta_get("backup_every_days", "") != days:
        db.meta_set("backup_every_days", days)
        db.conn.commit()


def config_bytes_for_backup(notes_dir: Path, backup_dir: Path) -> bytes:
    path = config_path()
    if path.is_file():
        read_config()
        if path.is_file():
            return path.read_bytes()
    return render_config(
        {
            "notes_dir": settings_path(notes_dir),
            "backup_dir": settings_path(backup_dir),
            "backup_every_days": str(DEFAULT_BACKUP_DAYS),
            "bullet_indent": str(BULLET_INDENT_DEFAULT),
            "note_name_hint": "true" if NOTE_NAME_HINT_DEFAULT else "false",
        }
    ).encode("utf-8")


def backup_existing_config() -> Path | None:
    path = config_path()
    if not path.is_file():
        return None
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    dest = path.with_name(f"config.bak-{stamp}")
    if dest.exists():
        dest = path.with_name(f"config.bak-{stamp}-{os.getpid()}")
    shutil.copy2(path, dest)
    return dest


def plain_os_error(folder: Path, err: OSError) -> str:
    reasons = {
        errno.EACCES: "You don't have permission to use this folder.",
        errno.EPERM: "You don't have permission to use this folder.",
        errno.ENOSPC: "The disk is full.",
        errno.EROFS: "That drive is read-only.",
        errno.ENOENT: "A folder above this one is missing.",
    }
    reason = reasons.get(err.errno, "The folder could not be created.")
    detail = (err.strerror or str(err)).strip()
    return f"Could not use this folder:\n{folder}\n\n{reason}\n\n{detail}"


def try_writable_dir(folder: Path) -> str:
    """Create a folder and prove a file can be written there. Empty string means it worked."""
    probe = folder / ".write-test"
    try:
        folder.mkdir(parents=True, exist_ok=True)
        probe.write_text("ok", encoding="utf-8")
        probe.unlink()
    except OSError as err:
        return plain_os_error(folder, err)
    if not folder.is_dir():
        return (
            f"Could not use this folder:\n{folder}\n\n"
            "The folder could not be created."
        )
    return ""


def prepare_notes_dir(notes: Path) -> str:
    err = try_writable_dir(notes)
    if err:
        return err
    return try_writable_dir(notes / "database")


def _create_both(notes: Path, backup: Path) -> str:
    err = prepare_notes_dir(notes)
    if err:
        return err
    return try_writable_dir(backup)


def path_is_synced(folder: Path) -> bool:
    try:
        resolved = folder.expanduser().resolve()
    except OSError:
        resolved = folder.expanduser()
    haystack = str(resolved).replace("\\", "/").lower()
    return any(marker in haystack for marker in _SYNC_MARKERS)


def keep_notes_aside(db_path: Path) -> Path | None:
    """Rename an existing notes file so a new one can be started. Nothing is deleted."""
    if not db_path.is_file():
        return None
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    dest = db_path.with_name(f"notes-kept-aside-{stamp}.db")
    if dest.exists():
        dest = db_path.with_name(f"notes-kept-aside-{stamp}-{os.getpid()}.db")
    db_path.rename(dest)
    for suffix in ("-wal", "-shm"):
        extra = Path(str(db_path) + suffix)
        if extra.is_file():
            extra.unlink()
    return dest


def show_folder_error(message: str) -> None:
    QMessageBox.critical(None, APP_TITLE, message)


def prompt_missing_folder(folder: Path) -> str:
    """retry, choose, create, or quit."""
    box = QMessageBox()
    box.setIcon(QMessageBox.Icon.Warning)
    box.setWindowTitle(APP_TITLE)
    box.setText("The notes folder is missing.")
    box.setInformativeText(
        f"{folder}\n\n"
        "It may have been renamed, or the drive may be unplugged. "
        "You can try again, choose another folder, or create this one."
    )
    retry = box.addButton("Retry", QMessageBox.ButtonRole.AcceptRole)
    choose = box.addButton("Choose another folder", QMessageBox.ButtonRole.ActionRole)
    create = box.addButton("Create it", QMessageBox.ButtonRole.ActionRole)
    quit_button = box.addButton("Quit", QMessageBox.ButtonRole.RejectRole)
    box.setDefaultButton(retry)
    box.exec()
    clicked = box.clickedButton()
    if clicked == choose:
        return "choose"
    if clicked == create:
        return "create"
    if clicked == retry:
        return "retry"
    return "quit"


def prompt_existing_notes(folder: Path) -> str:
    """use, new, choose, or quit."""
    box = QMessageBox()
    box.setIcon(QMessageBox.Icon.Question)
    box.setWindowTitle(APP_TITLE)
    box.setText("Notes were already found on this computer.")
    box.setInformativeText(
        f"{folder}\n\n"
        "Use these notes, start a new set, or choose another folder. "
        "Starting a new set keeps the notes already there aside. Nothing is deleted."
    )
    use = box.addButton("Use these notes", QMessageBox.ButtonRole.AcceptRole)
    start_new = box.addButton("Start a new set", QMessageBox.ButtonRole.ActionRole)
    choose = box.addButton("Choose another folder", QMessageBox.ButtonRole.ActionRole)
    quit_button = box.addButton("Quit", QMessageBox.ButtonRole.RejectRole)
    box.setDefaultButton(use)
    box.exec()
    clicked = box.clickedButton()
    if clicked == start_new:
        return "new"
    if clicked == choose:
        return "choose"
    if clicked == use:
        return "use"
    return "quit"


def prompt_synced_folder(folder: Path) -> str:
    """different or keep. The safe choice is the default."""
    box = QMessageBox()
    box.setIcon(QMessageBox.Icon.Warning)
    box.setWindowTitle(APP_TITLE)
    box.setText("This folder is inside a synced drive.")
    box.setInformativeText(
        f"{folder}\n\n"
        "The live notes should stay on this computer only. "
        "Two computers saving the same notes file can damage it. "
        "Backups in a synced folder are fine."
    )
    different = box.addButton("Choose a different folder", QMessageBox.ButtonRole.AcceptRole)
    keep = box.addButton("Use this folder anyway", QMessageBox.ButtonRole.DestructiveRole)
    box.setDefaultButton(different)
    box.exec()
    if box.clickedButton() == keep:
        return "keep"
    return "different"


def prompt_config_overwrite() -> bool:
    """Yes overwrites the config. No is the default."""
    box = QMessageBox()
    box.setIcon(QMessageBox.Icon.Question)
    box.setWindowTitle(APP_TITLE)
    box.setText("Do you want to overwrite the existing config file?")
    box.setInformativeText(
        "No leaves this computer's folders as they are. "
        "Yes keeps a safety copy of the current config first."
    )
    box.setStandardButtons(QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No)
    box.setDefaultButton(QMessageBox.StandardButton.No)
    return box.exec() == QMessageBox.StandardButton.Yes


def prompt_pick_folder(start: Path, title: str) -> Path | None:
    begin = start if start.is_dir() else (start.parent if start.parent.is_dir() else Path.home())
    picked = QFileDialog.getExistingDirectory(None, title, str(begin))
    if not picked:
        return None
    return Path(picked)


def choose_notes_folder(start: Path) -> Path | None:
    while True:
        picked = prompt_pick_folder(start, "Notes folder")
        if picked is None:
            return None
        if path_is_synced(picked) and prompt_synced_folder(picked) != "keep":
            continue
        return picked


def _resolve_missing(notes: Path, backup: Path, save: bool) -> tuple[Path, Path]:
    while True:
        if notes.is_dir():
            err = _create_both(notes, backup)
            if not err:
                if save:
                    write_config(notes, backup)
                return notes, backup
            show_folder_error(err)
        choice = prompt_missing_folder(notes)
        if choice == "quit":
            raise StartupStopped()
        if choice == "retry":
            continue
        if choice == "create":
            err = _create_both(notes, backup)
            if err:
                show_folder_error(err)
                continue
            if save:
                write_config(notes, backup)
            return notes, backup
        picked = choose_notes_folder(notes)
        if picked is None:
            continue
        err = _create_both(picked, backup)
        if err:
            show_folder_error(err)
            continue
        if save:
            write_config(picked, backup)
        return picked, backup


def _resolve_existing(notes: Path) -> tuple[Path, Path]:
    backup = default_backup_dir()
    while True:
        choice = prompt_existing_notes(notes)
        if choice == "quit":
            raise StartupStopped()
        if choice == "new":
            keep_notes_aside(notes_db_path(notes))
        elif choice == "choose":
            picked = choose_notes_folder(notes)
            if picked is None:
                continue
            notes = picked
        err = _create_both(notes, backup)
        if err:
            show_folder_error(err)
            continue
        write_config(notes, backup)
        return notes, backup


def _resolve_first_run() -> tuple[Path, Path]:
    notes = default_notes_dir()
    backup = default_backup_dir()
    err = _create_both(notes, backup)
    if not err:
        write_config(notes, backup)
        return notes, backup
    show_folder_error(err)
    return _resolve_missing(notes, backup, save=True)


def _same_path(left: Path, right: Path) -> bool:
    try:
        return left.expanduser().resolve() == right.expanduser().resolve()
    except OSError:
        return str(left.expanduser()) == str(right.expanduser())


def _safety_copy_tree(src: Path) -> Path:
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    dest = src.with_name(f"{src.name}.safety-{stamp}")
    if dest.exists():
        dest = src.with_name(f"{src.name}.safety-{stamp}-{os.getpid()}")
    shutil.copytree(src, dest)
    return dest


def _move_tree(src: Path, dest: Path) -> Path | None:
    """Copy src aside, then move it to dest. Dest must not already exist."""
    if not src.is_dir() or dest.exists():
        return None
    dest.parent.mkdir(parents=True, exist_ok=True)
    safety = _safety_copy_tree(src)
    shutil.move(str(src), str(dest))
    return safety


def old_notes_dir(home: Path) -> Path:
    return home / ".local" / "share" / "graystone-sticky-notes"


def old_config_dir(home: Path) -> Path:
    return home / ".config" / "graystone-sticky-notes"


def _chosen_path(cfg: dict | None, key: str) -> Path | None:
    if not cfg or cfg.get("_broken"):
        return None
    raw = str(cfg.get(key, "")).strip()
    if not raw:
        return None
    return Path(raw).expanduser()


def _dir_is_empty(path: Path) -> bool:
    if not path.exists():
        return True
    if not path.is_dir():
        return False
    return not any(path.iterdir())


def migrate_legacy_names(home: Path | None = None) -> None:
    """Move a previous default notes folder, settings folder, or backup folder.

    A folder the user chose is left where it is. A safety copy is made first.
    Nothing is deleted. If the copy fails, the original is not moved.
    """
    home = Path.home() if home is None else home
    notes_new = default_notes_dir()
    notes_old = old_notes_dir(home)
    backup_old = old_backup_dir()
    backup_new = default_backup_dir()
    cfg = read_config()
    chosen_notes = _chosen_path(cfg, "notes_dir")
    chosen_backup = _chosen_path(cfg, "backup_dir")
    custom_notes = (
        chosen_notes is not None
        and not _same_path(chosen_notes, notes_old)
        and not _same_path(chosen_notes, notes_new)
    )
    custom_backup = (
        chosen_backup is not None
        and not _same_path(chosen_backup, backup_old)
        and not _same_path(chosen_backup, backup_new)
    )
    if not custom_notes and notes_old.is_dir() and not notes_db_path(notes_new).is_file():
        if _dir_is_empty(notes_new):
            if notes_new.exists():
                notes_new.rmdir()
            _move_tree(notes_old, notes_new)
    config_old = old_config_dir(home)
    config_new = config_path().parent
    if config_old.is_dir() and not config_path().is_file() and _dir_is_empty(config_new):
        if config_new.exists():
            config_new.rmdir()
        _move_tree(config_old, config_new)
    cfg = read_config()
    chosen_notes = _chosen_path(cfg, "notes_dir")
    if (
        chosen_notes is not None
        and _same_path(chosen_notes, notes_old)
        and notes_db_path(notes_new).is_file()
    ):
        set_config_values({"notes_dir": settings_path(notes_new)})
    if custom_backup or not backup_old.is_dir() or _same_path(backup_old, backup_new):
        return
    if backup_new.exists():
        return
    if _move_tree(backup_old, backup_new) is None:
        return
    cfg = read_config()
    chosen_backup = _chosen_path(cfg, "backup_dir")
    if chosen_backup is None or _same_path(chosen_backup, backup_old):
        if config_path().is_file():
            set_config_values({"backup_dir": settings_path(backup_new)})


def resolve_startup() -> tuple[Path, Path]:
    """Decide the notes folder and backup folder, asking only when something is missing."""
    cfg = read_config()
    if cfg is None:
        notes = default_notes_dir()
        if notes_db_path(notes).is_file():
            return _resolve_existing(notes)
        return _resolve_first_run()
    backup = default_backup_dir()
    if cfg.get("_broken"):
        show_folder_error(
            "The settings file could not be read.\n\n"
            f"{config_path()}\n\n"
            "Choose where the notes should live."
        )
        return _resolve_missing(default_notes_dir(), backup, save=True)
    notes = Path(str(cfg["notes_dir"])).expanduser()
    raw_backup = str(cfg.get("backup_dir", "")).strip()
    if raw_backup:
        backup = Path(raw_backup).expanduser()
    if notes.is_dir():
        return notes, backup
    return _resolve_missing(notes, backup, save=True)


def validate_notes_file(path: Path) -> int:
    if not path.is_file():
        raise sqlite3.DatabaseError("That file is not a gStone notes backup.")
    try:
        conn = sqlite3.connect(f"{path.expanduser().resolve().as_uri()}?mode=ro", uri=True)
    except sqlite3.Error as err:
        raise sqlite3.DatabaseError("That file is not a gStone notes backup.") from err
    try:
        row = conn.execute("SELECT count(*) FROM notes").fetchone()
    except sqlite3.Error as err:
        raise sqlite3.DatabaseError("That file is not a gStone notes backup.") from err
    finally:
        conn.close()
    if row is None:
        raise sqlite3.DatabaseError("That file is not a gStone notes backup.")
    return int(row[0])


def open_backup(path: Path) -> OpenedBackup:
    """Check a backup before anything is changed. Close the result when finished."""
    path = path.expanduser()
    if not path.is_file():
        raise sqlite3.DatabaseError("That backup file is missing.")
    if zipfile.is_zipfile(path):
        temp = tempfile.TemporaryDirectory(prefix="gstone-restore-")
        try:
            with zipfile.ZipFile(path) as archive:
                names = set(archive.namelist())
                if "notes.db" not in names or ".." in Path("notes.db").parts:
                    raise sqlite3.DatabaseError("That file is not a gStone notes backup.")
                archive.extract("notes.db", temp.name)
                config = archive.read("config") if "config" in names else None
            db_path = Path(temp.name) / "notes.db"
            validate_notes_file(db_path)
        except sqlite3.DatabaseError:
            temp.cleanup()
            raise
        except (OSError, zipfile.BadZipFile, KeyError) as err:
            temp.cleanup()
            raise sqlite3.DatabaseError("That file is not a gStone notes backup.") from err
        return OpenedBackup(database=db_path, config=config, _tempdir=temp)
    validate_notes_file(path)
    return OpenedBackup(database=path, config=None)


def parse_config_bytes(blob: bytes) -> tuple[Path, Path]:
    """Notes folder and backup folder from a settings file, JSON or commented."""
    try:
        text = blob.decode("utf-8")
    except UnicodeError as err:
        raise sqlite3.DatabaseError("That backup's settings could not be read.") from err
    if text.lstrip().startswith("{"):
        try:
            data = json.loads(text)
        except json.JSONDecodeError as err:
            raise sqlite3.DatabaseError("That backup's settings could not be read.") from err
        if not isinstance(data, dict):
            raise sqlite3.DatabaseError("That backup's settings could not be read.")
        values = {
            key: _scalar_to_config(value)
            for key, value in data.items()
            if isinstance(key, str)
        }
    else:
        try:
            values = _parse_config_text(text)
        except configparser.Error as err:
            raise sqlite3.DatabaseError("That backup's settings could not be read.") from err
    if not str(values.get("notes_dir", "")).strip():
        raise sqlite3.DatabaseError("That backup's settings could not be read.")
    notes = Path(str(values["notes_dir"])).expanduser()
    raw_backup = str(values.get("backup_dir", "")).strip()
    backup = Path(raw_backup).expanduser() if raw_backup else default_backup_dir()
    return notes, backup


def restore_config_blob(blob: bytes) -> None:
    """Put a backed-up settings file back. An old JSON file is migrated, comments and all."""
    path = config_path()
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_file():
        backup_existing_config()
    try:
        text = blob.decode("utf-8")
    except UnicodeError as err:
        raise sqlite3.DatabaseError("That backup's settings could not be read.") from err
    _atomic_write_text(path, text)
    if text.lstrip().startswith("{"):
        migrated = read_config()
        if not migrated or migrated.get("_broken"):
            raise sqlite3.DatabaseError("That backup's settings could not be read.")


def copy_sqlite(src: Path, dest: Path) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    incoming = sqlite3.connect(src)
    try:
        if dest.exists():
            dest.unlink()
        target = sqlite3.connect(dest)
        try:
            incoming.backup(target)
        finally:
            target.close()
    finally:
        incoming.close()


def commit_restore(
    db: Database,
    opened: OpenedBackup,
    apply_config: bool,
    target_notes: Path | None,
    target_backup: Path | None,
) -> Database:
    """Replace the open notes. When asked, also write the backup's config."""
    if apply_config and target_notes is not None and target_backup is not None:
        current = notes_dir_of(db.path)
        try:
            same = target_notes.resolve() == current.resolve()
        except OSError:
            same = str(target_notes) == str(current)
        if not same:
            err = _create_both(target_notes, target_backup)
            if err:
                raise OSError(err)
            dest = notes_db_path(target_notes)
            if dest.is_file() and dest.resolve() != db.path.resolve():
                keep_notes_aside(dest)
            copy_sqlite(opened.database, dest)
            opened_new: Database | None = None
            try:
                opened_new = Database(dest)
                if opened.config is not None:
                    restore_config_blob(opened.config)
                write_config(target_notes, target_backup)
                opened_new.meta_set("backup_dir", str(target_backup))
                sync_backup_interval(opened_new)
                opened_new.conn.commit()
            except Exception:
                if opened_new is not None:
                    opened_new.close()
                raise
            db.close()
            return opened_new
        db.restore_from(opened.database)
        if opened.config is not None:
            restore_config_blob(opened.config)
        write_config(target_notes, target_backup)
        db.meta_set("backup_dir", str(target_backup))
        sync_backup_interval(db)
        db.conn.commit()
        return db
    db.restore_from(opened.database)
    db.meta_set("backup_dir", str(configured_backup_dir()))
    db.meta_set("backup_last", date.today().isoformat())
    db.conn.commit()
    return db


def clamp_backup_days(value: object) -> int:
    return clamp_int(value, DEFAULT_BACKUP_DAYS, 1, 7)


def backup_is_due(last: str | None, every_days: int, today: date) -> bool:
    """True when no backup date is stored, or every_days have passed."""
    if not last or not str(last).strip():
        return True
    try:
        previous = date.fromisoformat(str(last).strip()[:10])
    except ValueError:
        return True
    return (today - previous).days >= clamp_backup_days(every_days)


def backups_to_drop(paths: list[Path], keep: int = BACKUP_KEEP) -> list[Path]:
    ordered = sorted(paths, key=lambda path: (path.stat().st_mtime, path.name), reverse=True)
    return ordered[max(0, keep) :]


_REQUEST_RE = re.compile(r"^([A-Za-z][A-Za-z0-9_-]{0,31}):[ \t]+\S")
_URL_RE = re.compile(r"https?://[^\s<>\"']+")
_URL_TRAIL = ".,;:!?)]}"


def classify_request(body: str) -> str | None:
    """Bot name when the raw first line is like Alex: check the drive."""
    if not isinstance(body, str) or not body:
        return None
    match = _REQUEST_RE.match(body.split("\n", 1)[0])
    if match is None:
        return None
    return match.group(1)


def url_spans(text: str) -> list[tuple[int, int, str]]:
    """http and https spans. Trailing punctuation stays outside the link."""
    spans: list[tuple[int, int, str]] = []
    for match in _URL_RE.finditer(text):
        start = match.start()
        end = match.end()
        url = match.group()
        while url and url[-1] in _URL_TRAIL:
            url = url[:-1]
            end -= 1
        if "://" not in url or not url.split("://", 1)[1]:
            continue
        spans.append((start, end, url))
    return spans


def _rects_touch(
    x: int, y: int, width: int, height: int, ax: int, ay: int, aw: int, ah: int
) -> bool:
    return x < ax + aw and x + width > ax and y < ay + ah and y + height > ay


def _gap_to_area(
    x: int, y: int, width: int, height: int, ax: int, ay: int, aw: int, ah: int
) -> int:
    if x + width <= ax:
        dx = ax - (x + width)
    elif x >= ax + aw:
        dx = x - (ax + aw)
    else:
        dx = 0
    if y + height <= ay:
        dy = ay - (y + height)
    elif y >= ay + ah:
        dy = y - (ay + ah)
    else:
        dy = 0
    return dx * dx + dy * dy


def _slide_into(
    x: int, y: int, width: int, height: int, ax: int, ay: int, aw: int, ah: int
) -> tuple[int, int, int, int]:
    width = min(width, max(1, aw))
    height = min(height, max(1, ah))
    if x < ax:
        x = ax
    if y < ay:
        y = ay
    if x + width > ax + aw:
        x = ax + aw - width
    if y + height > ay + ah:
        y = ay + ah - height
    return x, y, width, height


def clamp_rect_to_areas(
    x: int, y: int, width: int, height: int, areas: list[tuple[int, int, int, int]]
) -> tuple[int, int, int, int]:
    """Keep a rectangle that still touches an area. Slide the others fully inside."""
    width = max(MIN_WIDTH, width)
    height = max(MIN_HEIGHT, height)
    if not areas:
        return x, y, width, height
    for area in areas:
        if _rects_touch(x, y, width, height, *area):
            return x, y, width, height
    nearest = min(areas, key=lambda area: _gap_to_area(x, y, width, height, *area))
    return _slide_into(x, y, width, height, *nearest)


def optional_text(row: sqlite3.Row, key: str) -> str | None:
    if key not in row.keys():
        return None
    value = row[key]
    if not isinstance(value, str):
        return None
    text = value.strip()
    return text or None


# --- markup -----------------------------------------------------------------
# The database stores this text form so a note can be read and edited with
# sqlite3 or any text-capable SQLite browser. The editor converts to and from it.


def escape_markup(text: str) -> str:
    return text.replace("\\", "\\\\").replace("*", "\\*").replace("__", "\\__")


def parse_inline(text: str) -> list[tuple[str, bool, bool, bool]]:
    """Split a line into (text, italic, bold, underline) runs. Unpaired markers stay literal."""
    pieces: list[tuple[str, str]] = []
    buf: list[str] = []

    def flush() -> None:
        if buf:
            pieces.append(("text", "".join(buf)))
            buf.clear()

    index = 0
    while index < len(text):
        if text[index] == "\\" and index + 1 < len(text):
            if text.startswith("\\__", index):
                buf.append("__")
                index += 3
                continue
            if text[index + 1] in "*\\":
                buf.append(text[index + 1])
                index += 2
                continue
        if text.startswith("__", index):
            flush()
            pieces.append(("mark", "u"))
            index += 2
            continue
        if text.startswith("**", index):
            flush()
            pieces.append(("mark", "b"))
            index += 2
            continue
        if text[index] == "*":
            flush()
            pieces.append(("mark", "i"))
            index += 1
            continue
        buf.append(text[index])
        index += 1
    flush()

    for kind, literal in (("b", "**"), ("i", "*"), ("u", "__")):
        indexes = [i for i, (sort, value) in enumerate(pieces) if sort == "mark" and value == kind]
        if len(indexes) % 2 == 1:
            pieces[indexes[-1]] = ("text", literal)

    runs: list[tuple[str, bool, bool, bool]] = []
    italic = False
    bold = False
    underline = False
    for sort, value in pieces:
        if sort == "mark":
            if value == "b":
                bold = not bold
            elif value == "u":
                underline = not underline
            else:
                italic = not italic
            continue
        if runs and runs[-1][1] is italic and runs[-1][2] is bold and runs[-1][3] is underline:
            runs[-1] = (runs[-1][0] + value, italic, bold, underline)
        else:
            runs.append((value, italic, bold, underline))
    return [run for run in runs if run[0]]


def _marker_is_bullet(rest: str) -> bool:
    return rest.startswith("- ") or rest.startswith("• ") or rest.startswith("\\- ")


def _bullet_space_gap(line: str, index: int) -> int | None:
    """0 to 8 spaces directly before '- ', or None when this spot is not that gap."""
    spaces = 0
    while index + spaces < len(line) and line[index + spaces] == " ":
        spaces += 1
        if spaces > BULLET_INDENT_MAX:
            return None
    if line.startswith("- ", index + spaces):
        return spaces
    return None


def parse_line(line: str, bullet_indent: int | None = None) -> tuple[int, str, bool]:
    """Return indent level, line text, and whether the line is a bullet.

    Levels come only from tabs. After those tabs, any run of 0 to 8 spaces
    directly before '- ' is the bullet gap, never another level. A '• ' or a
    stored '\\- ' still uses the configured gap, so an older line reads back.
    """
    if bullet_indent is None:
        bullet_indent = configured_bullet_indent()
    index = 0
    level = 0
    while True:
        if line.startswith("\t", index):
            level += 1
            index += 1
            continue
        gap = _bullet_space_gap(line, index)
        if gap is not None:
            index += gap
            break
        if bullet_indent > 0 and line.startswith(" " * bullet_indent, index):
            after = line[index + bullet_indent :]
            if _marker_is_bullet(after) and not after.startswith("- "):
                index += bullet_indent
                break
        # Notes saved with the old default of 2 stay top-level when the setting is now 3.
        if (
            bullet_indent == BULLET_INDENT_DEFAULT
            and bullet_indent != BULLET_INDENT_OLD_DEFAULT
            and line.startswith(" " * BULLET_INDENT_OLD_DEFAULT, index)
            and not line.startswith(" " * (BULLET_INDENT_OLD_DEFAULT + 1), index)
            and _marker_is_bullet(line[index + BULLET_INDENT_OLD_DEFAULT :])
            and not line.startswith("- ", index + BULLET_INDENT_OLD_DEFAULT)
        ):
            index += BULLET_INDENT_OLD_DEFAULT
            break
        if line.startswith("  ", index):
            level += 1
            index += 2
            continue
        break
    rest = line[index:]
    if rest.startswith("\\- "):
        return level, "- " + rest[3:], False
    if rest.startswith("- ") or rest.startswith("• "):
        return level, rest[2:], True
    return level, rest, False


def line_plain(text: str) -> str:
    return "".join(chunk for chunk, _italic, _bold, _underline in parse_inline(text))


def plain_title(body: str) -> str:
    """The All-menu title. Picture tokens are not shown."""
    saw_picture = False
    for line in body.split("\n"):
        _level, text, _bullet = parse_line(line)
        plain = line_plain(text)
        if PICTURE_MARK_RE.search(plain):
            saw_picture = True
        shown = " ".join(PICTURE_MARK_RE.sub(" ", plain).split())
        if shown:
            if len(shown) > 60:
                return shown[:59] + "…"
            return shown
    if saw_picture:
        return "[picture]"
    return "Sticky note"


_MONTHS = ("Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec")


def created_local(created_at: str) -> datetime | None:
    """The note's creation time in local time, or nothing when it cannot be read."""
    text = created_at.strip() if isinstance(created_at, str) else ""
    if not text:
        return None
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        stamp = datetime.fromisoformat(text)
    except ValueError:
        return None
    if stamp.tzinfo is None:
        stamp = stamp.replace(tzinfo=timezone.utc)
    return stamp.astimezone()


def _clock_text(stamp: datetime, *, seconds: bool) -> str:
    hour = stamp.hour % 12 or 12
    suffix = "am" if stamp.hour < 12 else "pm"
    if seconds:
        clock = f"{hour}:{stamp.minute:02d}:{stamp.second:02d}{suffix}"
    else:
        clock = f"{hour}:{stamp.minute:02d}{suffix}"
    if stamp.date() == datetime.now().astimezone().date():
        return clock
    return f"{stamp.day} {_MONTHS[stamp.month - 1]} {clock}"


def same_name_labels(notes: list["Note"]) -> dict[int, str]:
    """A time label for each note that shares its title. Unique titles are left out.

    A missing time keeps the old (#id) label. Two notes from the same second
    can still share a label.
    """
    titles = {note.id: plain_title(note.body) for note in notes}
    counts: dict[str, int] = {}
    for title in titles.values():
        counts[title] = counts.get(title, 0) + 1
    grouped: dict[str, list[Note]] = {}
    for note in notes:
        if counts[titles[note.id]] > 1:
            grouped.setdefault(titles[note.id], []).append(note)
    extras: dict[int, str] = {}
    for group in grouped.values():
        stamps = {note.id: created_local(note.created_at) for note in group}
        minute: dict[int, str | None] = {}
        for note in group:
            stamp = stamps[note.id]
            minute[note.id] = None if stamp is None else _clock_text(stamp, seconds=False)
        used: dict[str, int] = {}
        for label in minute.values():
            if label is not None:
                used[label] = used.get(label, 0) + 1
        for note in group:
            stamp = stamps[note.id]
            label = minute[note.id]
            if stamp is None or label is None:
                extras[note.id] = f"(#{note.id})"
                continue
            if used[label] > 1:
                extras[note.id] = _clock_text(stamp, seconds=True)
            else:
                extras[note.id] = label
    return extras


def _iter_runs(block: QTextBlock) -> list[tuple[bool, bool, bool, str]]:
    runs: list[tuple[bool, bool, bool, str]] = []
    iterator = block.begin()
    while not iterator.atEnd():
        fragment = iterator.fragment()
        text = fragment.text().replace("\u2029", "").replace("\r", "")
        identity = chip_identity(fragment.charFormat())
        pic_id = picture_identity(fragment.charFormat())
        if identity is not None:
            text = attachment_mark(identity[0])
            italic = False
            bold = False
            underline = False
        elif pic_id is not None:
            text = picture_mark(pic_id)
            italic = False
            bold = False
            underline = False
        elif text:
            text = text.replace(OBJECT_CHAR, "")
            italic = bool(fragment.charFormat().fontItalic())
            bold = fragment.charFormat().fontWeight() >= QFont.Weight.Bold
            # The link highlighter paints its own underline. Only a real one is saved.
            underline = bool(fragment.charFormat().fontUnderline())
        else:
            text = ""
            italic = False
            bold = False
            underline = False
        if text:
            if runs and runs[-1][0] is italic and runs[-1][1] is bold and runs[-1][2] is underline:
                runs[-1] = (italic, bold, underline, runs[-1][3] + text)
            else:
                runs.append((italic, bold, underline, text))
        iterator += 1
    return runs


def _logical_lines(block: QTextBlock) -> list[list[tuple[bool, bool, bool, str]]]:
    lines: list[list[tuple[bool, bool, bool, str]]] = [[]]
    for italic, bold, underline, text in _iter_runs(block):
        pieces = text.split("\u2028")
        for piece_index, piece in enumerate(pieces):
            if piece_index:
                lines.append([])
            if not piece:
                continue
            if (
                lines[-1]
                and lines[-1][-1][0] is italic
                and lines[-1][-1][1] is bold
                and lines[-1][-1][2] is underline
            ):
                lines[-1][-1] = (italic, bold, underline, lines[-1][-1][3] + piece)
            else:
                lines[-1].append((italic, bold, underline, piece))
    return lines


def _wrap_markup(text: str, italic: bool, bold: bool, underline: bool) -> str:
    escaped = escape_markup(text)
    if underline:
        escaped = f"__{escaped}__"
    if bold and italic:
        return f"***{escaped}***"
    if bold:
        return f"**{escaped}**"
    if italic:
        return f"*{escaped}*"
    return escaped


def _encode_runs(runs: list[tuple[bool, bool, bool, str]]) -> str:
    parts: list[str] = []
    for italic, bold, underline, text in runs:
        if not text:
            continue
        parts.append(_wrap_markup(text, italic, bold, underline))
    return "".join(parts)


def _logical_level(block: QTextBlock) -> int:
    stored = block.blockFormat().property(PROP_LIST_LEVEL)
    if type(stored) is int:
        return max(0, stored)
    text_list = block.textList()
    if text_list is not None:
        return max(0, text_list.format().indent() - 1)
    return max(0, block.blockFormat().indent())


def _block_point_size(block: QTextBlock) -> int:
    size = block.charFormat().fontPointSize()
    if size and size > 0:
        return int(size)
    return DEFAULT_FONT_SIZE


def dump_markup(document: QTextDocument) -> str:
    lines: list[str] = []
    bullet_indent = configured_bullet_indent()
    block = document.begin()
    while block.isValid():
        text_list = block.textList()
        if text_list is not None:
            level = _logical_level(block)
            prefix = ("\t" * level) + (" " * bullet_indent) + "- "
            literal_dash = False
        else:
            level = _logical_level(block)
            prefix = "\t" * level
            literal_dash = True
        for runs in _logical_lines(block):
            text = _encode_runs(runs)
            if literal_dash and text.startswith("- "):
                text = "\\" + text
            lines.append(prefix + text)
        block = block.next()
    return "\n".join(lines)


def _apply_block_style(
    cursor: QTextCursor,
    level: int,
    bullet: bool,
    point_size: int | None = None,
) -> None:
    text_list = cursor.currentList()
    if text_list is not None:
        text_list.remove(cursor.block())
    bullet_indent = configured_bullet_indent()
    block_format = cursor.blockFormat()
    block_format.setProperty(PROP_LIST_LEVEL, int(level))
    if not bullet:
        block_format.setLeftMargin(0)
        block_format.setIndent(level)
        cursor.setBlockFormat(block_format)
        return
    space = float(QFontMetrics(note_font(point_size)).horizontalAdvance(" "))
    if space <= 0:
        space = 6.0
    margin = bullet_indent * space + level * TAB_STEP_PX
    block_format.setIndent(0)
    block_format.setLeftMargin(margin)
    cursor.setBlockFormat(block_format)
    list_format = QTextListFormat()
    list_format.setStyle(QTextListFormat.Style.ListDisc)
    list_format.setIndent(0)
    cursor.createList(list_format)
    block_format = cursor.blockFormat()
    block_format.setProperty(PROP_LIST_LEVEL, int(level))
    block_format.setIndent(0)
    block_format.setLeftMargin(margin)
    cursor.setBlockFormat(block_format)


def load_markup(
    document: QTextDocument,
    markup: str,
    point_size: int = DEFAULT_FONT_SIZE,
    names: dict[str, str] | None = None,
) -> None:
    undo_enabled = document.isUndoRedoEnabled()
    document.setUndoRedoEnabled(False)
    try:
        document.clear()
        ensure_attachment_handler(document)
        ensure_picture_handler(document)
        document.setDefaultFont(note_font(point_size))
        document.setIndentWidth(24)
        document.setDocumentMargin(12)
        cursor = QTextCursor(document)
        cursor.beginEditBlock()
        lines = markup.split("\n") if markup else [""]
        # split("") is [""]; an empty note is one blank block. A markup value
        # of "" and a markup value that is missing both become one empty line.
        if markup == "":
            lines = [""]
        known = names or {}
        for index, line in enumerate(lines):
            if index:
                cursor.insertBlock()
            level, text, bullet = parse_line(line)
            _apply_block_style(cursor, level, bullet, point_size)
            write_line_content(cursor, text, known, point_size)
        cursor.endEditBlock()
    finally:
        document.setUndoRedoEnabled(undo_enabled)


def welcome_note_size() -> tuple[int, int]:
    """Client size for a new welcome note, so the text fits at 13pt.

    A little wider than the longest line, and tall enough for the text
    plus the toolbar, with a small gap under the last line. On a
    1920x1080 screen the note sits fully on screen.
    """
    document = QTextDocument()
    load_markup(document, WELCOME_BODY, DEFAULT_FONT_SIZE)
    document.setTextWidth(-1)
    width = max(DEFAULT_WIDTH, int(document.idealWidth()) + 32)
    document.setTextWidth(float(width))
    # 28px is the note toolbar. 16px is room under the last line.
    height = int(document.size().height()) + 28 + 16
    return width, max(MIN_HEIGHT, height)


def welcome_origin() -> tuple[int, int]:
    """Same corner as the first new note: 72px in from the top left."""
    screen = QApplication.primaryScreen()
    if screen is None:
        return 72, 72
    area = screen.availableGeometry()
    return area.x() + 72, area.y() + 72


def selected_blocks(cursor: QTextCursor) -> list[QTextBlock]:
    document = cursor.document()
    if not cursor.hasSelection():
        return [cursor.block()]
    start = cursor.selectionStart()
    end = cursor.selectionEnd()
    blocks: list[QTextBlock] = []
    block = document.findBlock(start)
    while block.isValid() and block.position() < end:
        blocks.append(block)
        block = block.next()
    return blocks or [cursor.block()]


def edit_blocks(editor: QTextEdit, mutator) -> None:
    cursor = editor.textCursor()
    blocks = selected_blocks(cursor)
    cursor.beginEditBlock()
    try:
        for block in blocks:
            mutator(block)
    finally:
        cursor.endEditBlock()


def toggle_bullet_block(block: QTextBlock) -> None:
    cursor = QTextCursor(block)
    text_list = block.textList()
    level = _logical_level(block)
    _apply_block_style(cursor, level, text_list is None, _block_point_size(block))


def indent_block(block: QTextBlock, delta: int) -> None:
    cursor = QTextCursor(block)
    point_size = _block_point_size(block)
    text_list = block.textList()
    if text_list is not None:
        level = _logical_level(block)
        new_level = level + delta
        if new_level < 0:
            _apply_block_style(cursor, 0, False, point_size)
            return
        _apply_block_style(cursor, new_level, True, point_size)
        return
    level = max(0, block.blockFormat().indent())
    _apply_block_style(cursor, max(0, level + delta), False, point_size)


def clean_format(italic: bool, bold: bool, underline: bool = False) -> QTextCharFormat:
    fmt = QTextCharFormat()
    fmt.setFontItalic(italic)
    fmt.setFontWeight(QFont.Weight.Bold if bold else QFont.Weight.Normal)
    fmt.setFontUnderline(underline)
    return fmt


def sanitize_range(document: QTextDocument, start: int, end: int) -> None:
    if end < start:
        start, end = end, start
    if start == end:
        return
    jobs: list[tuple[int, int, bool, bool, bool]] = []
    block = document.findBlock(start)
    while block.isValid() and block.position() < end:
        iterator = block.begin()
        while not iterator.atEnd():
            fragment = iterator.fragment()
            frag_start = fragment.position()
            frag_end = frag_start + fragment.length()
            if chip_identity(fragment.charFormat()) is not None or picture_identity(fragment.charFormat()):
                iterator += 1
                continue
            if frag_end > start and frag_start < end:
                jobs.append(
                    (
                        max(frag_start, start),
                        min(frag_end, end),
                        bool(fragment.charFormat().fontItalic()),
                        fragment.charFormat().fontWeight() >= QFont.Weight.Bold,
                        bool(fragment.charFormat().fontUnderline()),
                    )
                )
            iterator += 1
        block = block.next()
    cursor = QTextCursor(document)
    cursor.beginEditBlock()
    try:
        for job_start, job_end, italic, bold, underline in jobs:
            if job_start >= job_end:
                continue
            cursor.setPosition(job_start)
            cursor.setPosition(job_end, QTextCursor.MoveMode.KeepAnchor)
            cursor.setCharFormat(clean_format(italic, bold, underline))
    finally:
        cursor.endEditBlock()


def restyle_selection(cursor: QTextCursor, fmt: QTextCharFormat) -> None:
    """Apply a character format without turning a file chip into ordinary text."""
    if not cursor.hasSelection():
        return
    document = cursor.document()
    start = cursor.selectionStart()
    end = cursor.selectionEnd()
    spans: list[tuple[int, int]] = []
    block = document.findBlock(start)
    while block.isValid() and block.position() < end:
        iterator = block.begin()
        while not iterator.atEnd():
            fragment = iterator.fragment()
            if chip_identity(fragment.charFormat()) is None and picture_identity(fragment.charFormat()) is None:
                frag_start = fragment.position()
                frag_end = frag_start + fragment.length()
                if frag_end > start and frag_start < end:
                    spans.append((max(frag_start, start), min(frag_end, end)))
            iterator += 1
        block = block.next()
    cursor.beginEditBlock()
    try:
        for span_start, span_end in spans:
            if span_start >= span_end:
                continue
            cursor.setPosition(span_start)
            cursor.setPosition(span_end, QTextCursor.MoveMode.KeepAnchor)
            cursor.mergeCharFormat(fmt)
    finally:
        cursor.endEditBlock()


def typing_format(current: QTextCharFormat) -> QTextCharFormat:
    fmt = QTextCharFormat(current)
    fmt.setObjectType(QTextFormat.ObjectTypes.NoObject)
    fmt.clearProperty(PROP_ATTACH_ID)
    fmt.clearProperty(PROP_ATTACH_NAME)
    fmt.clearProperty(PROP_PICTURE_ID)
    return fmt


# --- database ---------------------------------------------------------------


@dataclass(frozen=True)
class Note:
    id: int
    body: str
    bg_color: str
    text_color: str
    font_size: int
    x: int | None
    y: int | None
    width: int
    height: int
    pinned: bool
    created_at: str
    updated_at: str
    for_bot: str | None
    status: str | None
    source: str
    dismissed: bool = False
    images: bytes | None = None
    attachments: bytes | None = None


def note_from_row(row: sqlite3.Row) -> Note:
    x = row["x"]
    y = row["y"]
    status = optional_text(row, "status")
    if status not in {"open", "done"}:
        status = None
    return Note(
        id=int(row["id"]),
        body=row["body"] if isinstance(row["body"], str) else "",
        bg_color=normalize_color(row["bg_color"], DEFAULT_BG),
        text_color=normalize_color(row["text_color"], DEFAULT_FG),
        font_size=clamp_int(row["font_size"], DEFAULT_FONT_SIZE, MIN_FONT_SIZE, MAX_FONT_SIZE),
        x=None if x is None else int(x),
        y=None if y is None else int(y),
        width=clamp_int(row["width"], DEFAULT_WIDTH, 160, 4000),
        height=clamp_int(row["height"], DEFAULT_HEIGHT, 120, 3000),
        pinned=as_bool(row["pinned"]),
        created_at=str(row["created_at"] or ""),
        updated_at=str(row["updated_at"] or ""),
        for_bot=optional_text(row, "for_bot"),
        status=status,
        source=optional_text(row, "source") or APP_SOURCE,
        dismissed=as_bool(row["dismissed"]) if "dismissed" in row.keys() else False,
        images=bytes(row["images"]) if "images" in row.keys() and isinstance(row["images"], (bytes, bytearray, memoryview)) and row["images"] else None,
        attachments=bytes(row["attachments"]) if "attachments" in row.keys() and isinstance(row["attachments"], (bytes, bytearray, memoryview)) and row["attachments"] else None,
    )


def _private_notes_tree(db_path: Path) -> None:
    """Notes file is private to the user. The notes folder is private too."""
    try:
        if db_path.is_file():
            os.chmod(db_path, 0o600)
        folder = db_path.parent
        if folder.is_dir():
            os.chmod(folder, 0o700)
        if folder.name == "database" and folder.parent.is_dir():
            os.chmod(folder.parent, 0o700)
    except OSError:
        return


class Database:
    def __init__(self, path: Path):
        self.path = path
        path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(path)
        self.closed = False
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA journal_mode=DELETE").fetchone()
        self.conn.execute("PRAGMA synchronous=FULL")
        self.conn.execute("PRAGMA busy_timeout=4000")
        self._create_schema()
        _private_notes_tree(path)

    def close(self) -> None:
        self.closed = True
        self.conn.close()

    def _create_schema(self) -> None:
        with self.conn:
            self.conn.execute(
                """
                CREATE TABLE IF NOT EXISTS notes (
                    id INTEGER PRIMARY KEY,
                    body TEXT NOT NULL DEFAULT '',
                    bg_color TEXT NOT NULL DEFAULT '#DDE5B5',
                    text_color TEXT NOT NULL DEFAULT '#1C1915',
                    font_size INTEGER NOT NULL DEFAULT 13,
                    x INTEGER,
                    y INTEGER,
                    width INTEGER NOT NULL DEFAULT 420,
                    height INTEGER NOT NULL DEFAULT 340,
                    pinned INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL,
                    updated_at TEXT NOT NULL
                )
                """
            )
            self.conn.execute(
                """
                CREATE TABLE IF NOT EXISTS meta (
                    key TEXT PRIMARY KEY,
                    value TEXT NOT NULL
                )
                """
            )
            columns = {row[1] for row in self.conn.execute("PRAGMA table_info(notes)")}
            if "font_size" not in columns:
                self.conn.execute(
                    "ALTER TABLE notes ADD COLUMN font_size INTEGER NOT NULL DEFAULT 13"
                )
            if "for_bot" not in columns:
                self.conn.execute("ALTER TABLE notes ADD COLUMN for_bot TEXT")
            if "status" not in columns:
                self.conn.execute("ALTER TABLE notes ADD COLUMN status TEXT")
            if "source" not in columns:
                self.conn.execute(
                    "ALTER TABLE notes ADD COLUMN source TEXT NOT NULL DEFAULT 'app'"
                )
            if "dismissed" not in columns:
                self.conn.execute(
                    "ALTER TABLE notes ADD COLUMN dismissed INTEGER NOT NULL DEFAULT 0"
                )
            if "images" not in columns:
                self.conn.execute("ALTER TABLE notes ADD COLUMN images BLOB")
            if "attachments" not in columns:
                self.conn.execute("ALTER TABLE notes ADD COLUMN attachments BLOB")
            self._backfill_requests()
            body_text = (
                "Use *italic*, **bold**, and __underline__ on one line. "
                "Start a line with '- ' for a bullet. "
                "Indent with a tab or two spaces. Write \\- at the start of a line "
                "for a literal '- ', \\* for a literal asterisk, "
                "and \\__ for a literal double underscore. "
                "***both*** is bold and italic. **__both__** is bold and underline. "
                "A file in the text is {{gsn:id}}. A picture in the text is {{gsnp:id}}. "
                "Leave those tokens in place."
            )
            colors_text = (
                "bg_color and text_color are #RRGGBB. "
                f"Default background {DEFAULT_BG} (pale green), default text {DEFAULT_FG}."
            )
            backup_text = (
                "Use Backup database in the app, or copy notes.db while the app is closed. "
                "Automatic backups go to ~/Documents/GStone Backups "
                "every 1 to 7 days (default 7) and the last 7 automatic copies are kept."
            )
            self.conn.executemany(
                "INSERT OR IGNORE INTO meta (key, value) VALUES (?, ?)",
                (
                    ("body_format", body_text),
                    ("colors", colors_text),
                    (
                        "font_size",
                        "font_size is the text size in points. Default 13. Range 8 to 72.",
                    ),
                    ("backup", backup_text),
                    (
                        "for_bot",
                        "If the first line starts with a bot name, a colon, whitespace, "
                        "and some text, for_bot is that name and status is open. "
                        "status is open or done. A later edit that keeps the same name "
                        "does not change status.",
                    ),
                    (
                        "source",
                        "source is app for a note made in the app, or the bot name "
                        "for a note a bot added.",
                    ),
                ),
            )
            self.conn.execute("UPDATE meta SET value = ? WHERE key = 'body_format'", (body_text,))
            self.conn.execute("UPDATE meta SET value = ? WHERE key = 'colors'", (colors_text,))
            self.conn.execute("UPDATE meta SET value = ? WHERE key = 'backup'", (backup_text,))
            self.conn.execute(
                "UPDATE meta SET value = ? WHERE key = 'source'",
                (
                    "source is app for a note made in the app, or the bot name "
                    "for a note a bot added.",
                ),
            )
            self.conn.execute(
                "INSERT OR IGNORE INTO meta (key, value) VALUES ('backup_every_days', ?)",
                (str(DEFAULT_BACKUP_DAYS),),
            )
            self.conn.execute(
                "INSERT OR IGNORE INTO meta (key, value) VALUES ('backup_dir', ?)",
                (str(default_backup_dir()),),
            )
            self._recolor_legacy_defaults()
            self._recolor_previous_default()
            self._migrate_inline_attachments()
            self._place_unmarked_pictures()

    def _backfill_requests(self) -> None:
        if not configured_word_tags():
            return
        rows = self.conn.execute(
            "SELECT id, body FROM notes WHERE for_bot IS NULL OR trim(for_bot) = ''"
        ).fetchall()
        jobs: list[tuple[str, str, int]] = []
        for row in rows:
            body = row["body"] if isinstance(row["body"], str) else ""
            name = classify_request(body)
            if name:
                jobs.append((name, "open", int(row["id"])))
        if not jobs:
            return
        self.conn.executemany(
            """
            UPDATE notes
               SET for_bot = ?, status = ?
             WHERE id = ? AND (for_bot IS NULL OR trim(for_bot) = '')
            """,
            jobs,
        )

    def _recolor_legacy_defaults(self) -> None:
        """One pass: untouched bright-yellow notes pick up the deeper default."""
        if self.meta_get("legacy_colors_updated") == "1":
            return
        self.conn.execute(
            """
            UPDATE notes
               SET bg_color = ?, text_color = ?
             WHERE upper(bg_color) = ? AND upper(text_color) = ?
            """,
            (DEFAULT_BG, DEFAULT_FG, LEGACY_BG, LEGACY_FG),
        )
        self.meta_set("legacy_colors_updated", "1")

    def _recolor_previous_default(self) -> None:
        """One pass: notes still on the mustard default pick up the pale one.

        A note matches only when both colours are the old pair. A colour
        chosen by hand uses some other background or text colour and stays.
        """
        if self.meta_get("previous_default_recolored") == "1":
            return
        self.conn.execute(
            """
            UPDATE notes
               SET bg_color = ?, text_color = ?
             WHERE upper(bg_color) = ? AND upper(text_color) = ?
            """,
            (DEFAULT_BG, DEFAULT_FG, PREVIOUS_DEFAULT_BG, DEFAULT_FG),
        )
        self.meta_set("previous_default_recolored", "1")

    def _migrate_inline_attachments(self) -> None:
        """Move files that used to sit in the bottom bar to the end of the text."""
        if self.meta_get("attachments_inline") == "1":
            return
        rows = self.conn.execute("SELECT id, body, attachments FROM notes").fetchall()
        for row in rows:
            items = unpack_attachments(row["attachments"])
            if not items:
                continue
            body = row["body"] if isinstance(row["body"], str) else ""
            stored: list[tuple[str, str, bytes]] = []
            taken = {file_id for file_id, _name, _data in items if file_id}
            for file_id, name, data in items:
                if not re.fullmatch(r"[0-9a-f]{8}", file_id):
                    file_id = new_attachment_id(taken)
                    taken.add(file_id)
                stored.append((file_id, attachment_name(name), data))
            new_body = place_legacy_marks(body, [file_id for file_id, _name, _data in stored])
            self.conn.execute(
                "UPDATE notes SET body = ?, attachments = ? WHERE id = ?",
                (new_body, pack_attachments(stored), int(row["id"])),
            )
        self.meta_set("attachments_inline", "1")

    def _place_unmarked_pictures(self) -> None:
        """Give every stored picture a place in the text.

        Pictures used to sit in a strip under the editor, so the text had
        no token for them. A picture whose token is missing is put at the
        end. Text already in the note is left as it is. Running this again
        does nothing once every picture has its token.
        """
        rows = self.conn.execute("SELECT id, body, images FROM notes").fetchall()
        for row in rows:
            raw = row["images"]
            items = unpack_image_items(raw)
            if not items:
                continue
            taken = {pic_id for pic_id, _png in items if re.fullmatch(r"[0-9a-f]{8}", pic_id)}
            stored: list[tuple[str, bytes]] = []
            for pic_id, png in items:
                if not re.fullmatch(r"[0-9a-f]{8}", pic_id):
                    pic_id = new_attachment_id(taken)
                    taken.add(pic_id)
                stored.append((pic_id, png))
            body = row["body"] if isinstance(row["body"], str) else ""
            new_body = place_picture_marks(body, [pic_id for pic_id, _png in stored])
            new_blob = pack_image_items(stored)
            old_blob = bytes(raw) if isinstance(raw, (bytes, bytearray, memoryview)) else b""
            if new_body == body and new_blob == old_blob:
                continue
            self.conn.execute(
                "UPDATE notes SET body = ?, images = ? WHERE id = ?",
                (new_body, new_blob, int(row["id"])),
            )

    def meta_get(self, key: str, default: str = "") -> str:
        row = self.conn.execute("SELECT value FROM meta WHERE key = ?", (key,)).fetchone()
        if row is None or not isinstance(row[0], str):
            return default
        return row[0]

    def meta_set(self, key: str, value: str) -> None:
        self.conn.execute(
            """
            INSERT INTO meta (key, value) VALUES (?, ?)
            ON CONFLICT(key) DO UPDATE SET value = excluded.value
            """,
            (key, value),
        )

    def data_version(self) -> int:
        row = self.conn.execute("PRAGMA data_version").fetchone()
        return int(row[0])

    def classify_if_unset(self, note: Note) -> Note:
        if not configured_word_tags():
            return note
        if note.for_bot:
            return note
        name = classify_request(note.body)
        if not name:
            return note
        with self.conn:
            self.conn.execute(
                """
                UPDATE notes
                   SET for_bot = ?, status = ?
                 WHERE id = ? AND (for_bot IS NULL OR trim(for_bot) = '')
                """,
                (name, "open", note.id),
            )
        fresh = self.get(note.id)
        return note if fresh is None else fresh

    def all_notes(self) -> list[Note]:
        rows = self.conn.execute("SELECT * FROM notes ORDER BY id").fetchall()
        return [note_from_row(row) for row in rows]

    def get(self, note_id: int) -> Note | None:
        row = self.conn.execute("SELECT * FROM notes WHERE id = ?", (note_id,)).fetchone()
        return None if row is None else note_from_row(row)

    def create_note(
        self,
        *,
        body: str = "",
        x: int | None = None,
        y: int | None = None,
        width: int = DEFAULT_WIDTH,
        height: int = DEFAULT_HEIGHT,
        bg_color: str = DEFAULT_BG,
        text_color: str = DEFAULT_FG,
        font_size: int = DEFAULT_FONT_SIZE,
        pinned: bool = False,
        source: str = APP_SOURCE,
    ) -> Note:
        stamp = utc_now()
        bot = classify_request(body) if configured_word_tags() else None
        source_text = source.strip() if isinstance(source, str) and source.strip() else APP_SOURCE
        bg = normalize_color(bg_color, DEFAULT_BG)
        fg = normalize_color(text_color, DEFAULT_FG)
        size = clamp_int(font_size, DEFAULT_FONT_SIZE, MIN_FONT_SIZE, MAX_FONT_SIZE)
        with self.conn:
            cursor = self.conn.execute(
                """
                INSERT INTO notes (
                    body, bg_color, text_color, font_size, x, y, width, height, pinned,
                    created_at, updated_at, for_bot, status, source
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    body,
                    bg,
                    fg,
                    size,
                    x,
                    y,
                    width,
                    height,
                    int(pinned),
                    stamp,
                    stamp,
                    bot,
                    "open" if bot else None,
                    source_text,
                ),
            )
            note_id = int(cursor.lastrowid)
        note = self.get(note_id)
        if note is None:
            raise sqlite3.DatabaseError(f"Could not read new note {note_id}")
        return note

    def add_welcome_note(self) -> Note | None:
        """Add the welcome note once, and only when the file has no notes."""
        if self.meta_get("welcome_shown") == "1":
            return None
        if self.all_notes():
            return None
        width, height = welcome_note_size()
        x, y = welcome_origin()
        note = self.create_note(
            body=WELCOME_BODY,
            x=x,
            y=y,
            width=width,
            height=height,
        )
        self.meta_set("welcome_shown", "1")
        self.conn.commit()
        return note

    def update_body(self, note_id: int, body: str) -> bool:
        row = self.conn.execute(
            "SELECT for_bot, status FROM notes WHERE id = ?", (note_id,)
        ).fetchone()
        if row is None:
            return False
        if not configured_word_tags():
            with self.conn:
                cursor = self.conn.execute(
                    "UPDATE notes SET body = ?, updated_at = ? WHERE id = ?",
                    (body, utc_now(), note_id),
                )
                return cursor.rowcount > 0
        new_bot = classify_request(body)
        old_bot = optional_text(row, "for_bot")
        old_status = row["status"] if row["status"] in ("open", "done") else None
        if new_bot is None:
            for_bot: str | None = None
            status: str | None = None
        elif new_bot != old_bot or old_status is None:
            for_bot = new_bot
            status = "open"
        else:
            for_bot = new_bot
            status = old_status
        with self.conn:
            cursor = self.conn.execute(
                """
                UPDATE notes
                   SET body = ?, for_bot = ?, status = ?, updated_at = ?
                 WHERE id = ?
                """,
                (body, for_bot, status, utc_now(), note_id),
            )
            return cursor.rowcount > 0

    def update_colors(self, note_id: int, bg_color: str, text_color: str) -> None:
        bg = normalize_color(bg_color, DEFAULT_BG)
        fg = normalize_color(text_color, DEFAULT_FG)
        with self.conn:
            self.conn.execute(
                """
                UPDATE notes
                   SET bg_color = ?, text_color = ?, updated_at = ?
                 WHERE id = ?
                """,
                (
                    bg,
                    fg,
                    utc_now(),
                    note_id,
                ),
            )

    def set_dismissed(self, note_id: int, dismissed: bool) -> None:
        with self.conn:
            self.conn.execute(
                "UPDATE notes SET dismissed = ? WHERE id = ?",
                (1 if dismissed else 0, note_id),
            )

    def master_id(self) -> int | None:
        """Oldest note. Closing that one saves every note and quits."""
        row = self.conn.execute(
            "SELECT id FROM notes ORDER BY created_at ASC, id ASC LIMIT 1"
        ).fetchone()
        return None if row is None else int(row[0])

    def update_geometry(self, note_id: int, x: int, y: int, width: int, height: int) -> None:
        with self.conn:
            self.conn.execute(
                """
                UPDATE notes
                   SET x = ?, y = ?, width = ?, height = ?, updated_at = ?
                 WHERE id = ?
                """,
                (x, y, width, height, utc_now(), note_id),
            )

    def update_font_size(self, note_id: int, font_size: int) -> None:
        size = clamp_int(font_size, DEFAULT_FONT_SIZE, MIN_FONT_SIZE, MAX_FONT_SIZE)
        with self.conn:
            self.conn.execute(
                "UPDATE notes SET font_size = ?, updated_at = ? WHERE id = ?",
                (size, utc_now(), note_id),
            )

    def update_images(self, note_id: int, blob: bytes | None) -> bool:
        row = self.conn.execute("SELECT id FROM notes WHERE id = ?", (note_id,)).fetchone()
        if row is None:
            return False
        with self.conn:
            cursor = self.conn.execute(
                "UPDATE notes SET images = ?, updated_at = ? WHERE id = ?",
                (blob, utc_now(), note_id),
            )
            return cursor.rowcount > 0

    def update_attachments(self, note_id: int, blob: bytes | None) -> bool:
        row = self.conn.execute("SELECT id FROM notes WHERE id = ?", (note_id,)).fetchone()
        if row is None:
            return False
        with self.conn:
            cursor = self.conn.execute(
                "UPDATE notes SET attachments = ?, updated_at = ? WHERE id = ?",
                (blob, utc_now(), note_id),
            )
            return cursor.rowcount > 0

    def update_pinned(self, note_id: int, pinned: bool) -> None:
        with self.conn:
            self.conn.execute(
                "UPDATE notes SET pinned = ?, updated_at = ? WHERE id = ?",
                (int(pinned), utc_now(), note_id),
            )

    def delete_note(self, note_id: int) -> None:
        with self.conn:
            self.conn.execute("DELETE FROM notes WHERE id = ?", (note_id,))

    def backup_dir(self) -> Path:
        raw = self.meta_get("backup_dir", "").strip()
        if not raw:
            return default_backup_dir()
        return Path(raw).expanduser()

    def backup_every_days(self) -> int:
        return clamp_backup_days(self.meta_get("backup_every_days", str(DEFAULT_BACKUP_DAYS)))

    def write_backup(self, dest: Path) -> Path:
        dest.parent.mkdir(parents=True, exist_ok=True)
        target = sqlite3.connect(dest)
        try:
            self.conn.backup(target)
        finally:
            target.close()
        return dest

    def backup(self) -> Path:
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        dest = self.path.parent / f"notes-backup-{stamp}.db"
        if dest.exists():
            dest = self.path.parent / f"notes-backup-{stamp}-{os.getpid()}.db"
        return self.write_backup(dest)

    def write_bundle(self, dest: Path) -> Path:
        """Write a .gstone backup containing the notes and a copy of the config."""
        dest = Path(dest)
        if dest.suffix.lower() != ".gstone":
            dest = dest.with_name(dest.name + ".gstone")
        dest.parent.mkdir(parents=True, exist_ok=True)
        notes_dir = notes_dir_of(self.path)
        config_blob = config_bytes_for_backup(notes_dir, self.backup_dir())
        fd, tmp_name = tempfile.mkstemp(prefix=".gstone-", suffix=".tmp", dir=dest.parent)
        os.close(fd)
        tmp_path = Path(tmp_name)
        try:
            with tempfile.TemporaryDirectory(prefix="gstone-backup-") as tmp:
                db_file = Path(tmp) / "notes.db"
                self.write_backup(db_file)
                with zipfile.ZipFile(tmp_path, "w", compression=zipfile.ZIP_DEFLATED) as archive:
                    archive.write(db_file, "notes.db")
                    archive.writestr("config", config_blob)
            os.replace(tmp_path, dest)
            try:
                os.chmod(dest, 0o600)
            except OSError:
                pass
        except Exception:
            tmp_path.unlink(missing_ok=True)
            raise
        return dest

    def maybe_auto_backup(self, today: date | None = None) -> Path | None:
        today = date.today() if today is None else today
        if not backup_is_due(self.meta_get("backup_last", ""), self.backup_every_days(), today):
            return None
        folder = self.backup_dir()
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        dest = folder / f"{AUTO_BACKUP_PREFIX}{stamp}.gstone"
        if dest.exists():
            dest = folder / f"{AUTO_BACKUP_PREFIX}{stamp}-{os.getpid()}.gstone"
        self.write_bundle(dest)
        self._prune_auto_backups(folder)
        self.meta_set("backup_last", today.isoformat())
        self.conn.commit()
        return dest

    def _prune_auto_backups(self, folder: Path) -> None:
        paths = [
            path
            for path in folder.glob(f"{AUTO_BACKUP_PREFIX}*.gstone")
            if path.is_file()
        ]
        for path in backups_to_drop(paths, BACKUP_KEEP):
            path.unlink()

    def restore_from(self, src: Path) -> None:
        src = src.expanduser().resolve()
        if src == self.path.resolve():
            raise sqlite3.DatabaseError("Choose a backup file, not the live database.")
        if not src.is_file():
            raise sqlite3.DatabaseError("That backup file is missing.")
        incoming = sqlite3.connect(src)
        try:
            incoming.execute("SELECT count(*) FROM notes").fetchone()
            incoming.backup(self.conn)
        finally:
            incoming.close()
        self._create_schema()
        self.conn.commit()


# --- editor -----------------------------------------------------------------


class LinkHighlighter(QSyntaxHighlighter):
    def __init__(self, editor: "NoteEditor") -> None:
        super().__init__(editor.document())
        self._editor = editor

    def highlightBlock(self, text: str) -> None:  # noqa: N802 - Qt override
        color = QColor(self._editor.link_color)
        for start, end, url in url_spans(text):
            fmt = QTextCharFormat()
            fmt.setForeground(color)
            fmt.setFontUnderline(True)
            fmt.setAnchor(True)
            fmt.setAnchorHref(url)
            self.setFormat(start, end - start, fmt)


class NoteEditor(QTextEdit):
    editingFinished = Signal()
    editingActivity = Signal()
    indentRequested = Signal(int)
    fontStepRequested = Signal(int)

    def __init__(self) -> None:
        super().__init__()
        self._guard = False
        self.link_color = LINK_LIGHT
        self._link_press = None
        self._idle = QTimer(self)
        self._idle.setSingleShot(True)
        self._idle.setInterval(SAVE_AFTER_MS)
        self._idle.timeout.connect(self.editingFinished.emit)
        self.textChanged.connect(self._on_text_changed)
        self._name_hint = False
        self._bold_guard = False
        self.document().contentsChange.connect(self._keep_first_line_bold)
        self.cursorPositionChanged.connect(self._keep_first_line_bold)
        self.setAcceptRichText(True)
        self.setFont(note_font())
        self.document().setDefaultFont(note_font())
        self.document().setIndentWidth(24)
        self.document().setDocumentMargin(12)
        self.setFrameStyle(0)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setLineWrapMode(QTextEdit.LineWrapMode.WidgetWidth)
        self.setTabChangesFocus(False)
        self.setMouseTracking(True)
        self.viewport().setMouseTracking(True)
        self._files: dict[str, tuple[str, bytes]] = {}
        self._pictures: dict[str, bytes] = {}
        ensure_attachment_handler(self.document())
        ensure_picture_handler(self.document())
        self._links = LinkHighlighter(self)

    def _picture_store(self) -> dict[str, QImage]:
        store = getattr(self.document(), "_gsn_pictures", None)
        if not isinstance(store, dict):
            store = {}
            self.document()._gsn_pictures = store  # noqa: SLF001 - pictures for this document
        return store

    def set_pictures(self, items: list[tuple[str, bytes]]) -> None:
        self._pictures = {}
        images: dict[str, QImage] = {}
        for pic_id, png in items:
            if not re.fullmatch(r"[0-9a-f]{8}", pic_id):
                continue
            self._pictures[pic_id] = png
            image = QImage()
            if image.loadFromData(png, "PNG") and not image.isNull():
                images[pic_id] = image
        self.document()._gsn_pictures = images  # noqa: SLF001 - pictures for this document
        ensure_picture_handler(self.document())

    def add_picture_bytes(self, items: list[tuple[str, bytes]]) -> None:
        store = self._picture_store()
        for pic_id, png in items:
            if not re.fullmatch(r"[0-9a-f]{8}", pic_id):
                continue
            self._pictures[pic_id] = png
            image = QImage()
            if image.loadFromData(png, "PNG") and not image.isNull():
                store[pic_id] = image
        ensure_picture_handler(self.document())

    def set_files(self, files: dict[str, tuple[str, bytes]]) -> None:
        self._files = dict(files)

    def file_names(self) -> dict[str, str]:
        return {file_id: name for file_id, (name, _data) in self._files.items()}

    def _object_fragment(self, pos, accept):
        """The object under a mouse click. Blank space after it is not a hit."""
        cursor = self.cursorForPosition(pos)
        document = self.document()
        probes = []
        if cursor.position() > 0:
            probes.append(cursor.position() - 1)
        probes.append(cursor.position())
        seen: set[int] = set()
        for probe in probes:
            if probe in seen or probe < 0:
                continue
            seen.add(probe)
            block = document.findBlock(probe)
            iterator = block.begin()
            while not iterator.atEnd():
                fragment = iterator.fragment()
                start = fragment.position()
                end = start + fragment.length()
                if not (start <= probe < end and accept(fragment.charFormat())):
                    iterator += 1
                    continue
                left_cursor = QTextCursor(document)
                left_cursor.setPosition(start)
                right_cursor = QTextCursor(document)
                right_cursor.setPosition(min(end, max(start, document.characterCount() - 1)))
                left = self.cursorRect(left_cursor)
                right = self.cursorRect(right_cursor)
                span_left = min(left.x(), right.x())
                span_right = max(left.x(), right.x())
                if span_right <= span_left:
                    span_right = span_left + 8
                if (
                    span_left - 2 <= pos.x() <= span_right + 2
                    and left.top() - 2 <= pos.y() <= left.bottom() + 2
                ):
                    return fragment
                iterator += 1
        return None

    def chip_fragment(self, pos):
        """The chip under a mouse click. Blank space after a chip is not a hit."""
        return self._object_fragment(pos, lambda fmt: chip_identity(fmt) is not None)

    def picture_fragment(self, pos):
        """The picture under a mouse click. Blank space after a picture is not a hit."""
        return self._object_fragment(pos, lambda fmt: picture_identity(fmt) is not None)

    def _beside_chip(self) -> bool:
        cursor = self.textCursor()
        if chip_identity(cursor.charFormat()) is not None:
            return True
        if cursor.atBlockEnd():
            return False
        probe = QTextCursor(cursor)
        if probe.movePosition(QTextCursor.MoveOperation.NextCharacter, QTextCursor.MoveMode.KeepAnchor):
            return chip_identity(probe.charFormat()) is not None
        return False

    def _beside_picture(self) -> bool:
        cursor = self.textCursor()
        if picture_identity(cursor.charFormat()) is not None:
            return True
        if cursor.atBlockEnd():
            return False
        probe = QTextCursor(cursor)
        if probe.movePosition(QTextCursor.MoveOperation.NextCharacter, QTextCursor.MoveMode.KeepAnchor):
            return picture_identity(probe.charFormat()) is not None
        return False

    def _note_point_size(self) -> int:
        window = self.window()
        if isinstance(window, NoteWindow):
            return window.font_size
        return DEFAULT_FONT_SIZE

    def _clear_chip_typing_format(self) -> None:
        """New text beside a chip uses the note font, not the chip's format."""
        if self.textCursor().hasSelection():
            return
        current = self.currentCharFormat()
        if (
            not self._beside_chip()
            and not self._beside_picture()
            and current.objectType() not in {ATTACH_OBJECT, PICTURE_OBJECT}
        ):
            return
        self.setCurrentCharFormat(note_typing_format(self._note_point_size()))

    def chip_at(self, pos) -> tuple[str, str] | None:
        fragment = self.chip_fragment(pos)
        if fragment is None:
            return None
        return chip_identity(fragment.charFormat())

    def set_guard(self, guard: bool) -> None:
        self._guard = guard
        if guard:
            self._idle.stop()

    def stop_idle(self) -> None:
        self._idle.stop()

    def pending_save(self) -> bool:
        return self._idle.isActive()

    def set_link_color(self, color: str) -> None:
        if color == self.link_color:
            return
        self.link_color = color
        self._links.rehighlight()

    def _on_text_changed(self) -> None:
        if self._guard:
            return
        self.editingActivity.emit()
        self._idle.start()

    def focusOutEvent(self, event) -> None:  # noqa: N802 - Qt override
        super().focusOutEvent(event)
        if self._guard:
            return
        self._idle.stop()
        self.editingFinished.emit()

    def mousePressEvent(self, event) -> None:  # noqa: N802 - Qt override
        self._link_press = event.position().toPoint()
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event) -> None:  # noqa: N802 - Qt override
        super().mouseMoveEvent(event)
        tip = self.link_hover_tip(event.position().toPoint())
        if self.viewport().toolTip() != tip:
            self.viewport().setToolTip(tip)

    def mouseReleaseEvent(self, event) -> None:  # noqa: N802 - Qt override
        super().mouseReleaseEvent(event)
        if event.button() != Qt.MouseButton.LeftButton:
            return
        release = event.position().toPoint()
        if self._link_press is not None and (release - self._link_press).manhattanLength() <= 4:
            if not (event.modifiers() & Qt.KeyboardModifier.ControlModifier):
                identity = self.chip_at(release)
                window = self.window()
                if identity is not None and isinstance(window, NoteWindow):
                    window.open_file(identity[0])
                    return
        if not (event.modifiers() & Qt.KeyboardModifier.ControlModifier):
            return
        if self._link_press is None:
            return
        if (release - self._link_press).manhattanLength() > 4:
            return
        self._open_link_at(release)

    def link_at(self, pos) -> str | None:
        """The http or https address under pos, in viewport coordinates."""
        cursor = self.cursorForPosition(pos)
        local = cursor.positionInBlock()
        for start, end, url in url_spans(cursor.block().text()):
            if start <= local < end:
                return url
        return None

    def link_hover_tip(self, pos) -> str:
        if self.link_at(pos):
            return "Ctrl+click to open"
        return ""

    def _open_link_at(self, pos) -> None:
        url = self.link_at(pos)
        if url:
            self._open_url(url)

    def _open_url(self, url: str) -> None:
        if url_spans(url) != [(0, len(url), url)]:
            return
        try:
            subprocess.Popen(
                ["xdg-open", url],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                start_new_session=True,
            )
        except OSError:
            window = self.window()
            if isinstance(window, NoteWindow):
                window.status.setText("Link")

    def _first_line_blank(self) -> bool:
        block = self.document().firstBlock()
        if not block.isValid():
            return True
        raw = block.text().replace(OBJECT_CHAR, "").replace("\u2028", "").replace("\u2029", "")
        return raw == ""

    def _keep_first_line_bold(self, *_args) -> None:
        """An empty first line with the hint showing types in bold, including after a clear."""
        if self._bold_guard or self._guard or not self._name_hint or not self._first_line_blank():
            return
        cursor = self.textCursor()
        if cursor.blockNumber() != 0 or cursor.hasSelection():
            return
        current = self.currentCharFormat()
        if current.fontWeight() >= QFont.Weight.Bold:
            return
        fixed = typing_format(current)
        fixed.setFontWeight(QFont.Weight.Bold)
        size = current.fontPointSize()
        if size and size > 0:
            fixed.setFontPointSize(size)
        self._bold_guard = True
        try:
            self.setCurrentCharFormat(fixed)
        finally:
            self._bold_guard = False

    def paintEvent(self, event) -> None:  # noqa: N802 - Qt override
        super().paintEvent(event)
        if not self._name_hint or not self._first_line_blank():
            return
        painter = QPainter(self.viewport())
        try:
            background = self.palette().color(QPalette.ColorRole.Base)
            grey = hint_grey(background)
            painter.setPen(grey)
            font = QFont(self.font())
            font.setBold(True)
            painter.setFont(font)
            rect = self.cursorRect(QTextCursor(self.document().firstBlock()))
            painter.drawText(
                rect.adjusted(0, 0, 280, 0),
                Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                "Note Name",
            )
        finally:
            painter.end()

    def _break_line(self, char_fmt: QTextCharFormat) -> None:
        """Start one line and give it char_fmt in the same step.

        Setting the format afterwards makes Qt spend the next Enter on that
        format, so the second Enter after a title does nothing.
        """
        cursor = self.textCursor()
        cursor.insertBlock(cursor.blockFormat(), char_fmt)
        self.setTextCursor(cursor)

    def keyPressEvent(self, event: QKeyEvent) -> None:  # noqa: N802 - Qt override
        self._clear_chip_typing_format()
        key = event.key()
        mods = event.modifiers()
        shift = bool(mods & Qt.KeyboardModifier.ShiftModifier)
        ctrl = bool(mods & Qt.KeyboardModifier.ControlModifier)
        alt = bool(mods & Qt.KeyboardModifier.AltModifier)
        if key == Qt.Key.Key_Tab and not shift and not ctrl and not alt:
            self.indentRequested.emit(1)
            event.accept()
            return
        if key == Qt.Key.Key_Backtab or (key == Qt.Key.Key_Tab and shift and not ctrl and not alt):
            self.indentRequested.emit(-1)
            event.accept()
            return
        if key in (Qt.Key.Key_Return, Qt.Key.Key_Enter) and not ctrl and not alt:
            cursor = self.textCursor()
            beside = self._beside_chip() or self._beside_picture()
            leave_title = self._name_hint and cursor.blockNumber() == 0 and not beside
            in_list = cursor.block().textList() is not None
            if in_list and not beside and not leave_title:
                super().keyPressEvent(event)
                return
            # The first line of a new note is bold. The next line is not.
            # Enter beside a chip or a picture starts a line and does not open the file.
            if leave_title or beside:
                char_fmt = note_typing_format(self._note_point_size())
            else:
                char_fmt = typing_format(self.currentCharFormat())
            self._break_line(char_fmt)
            event.accept()
            return
        if key == Qt.Key.Key_Space and not shift and not ctrl and not alt and self._try_dash_bullet():
            event.accept()
            return
        if ctrl and not shift and not alt and key == Qt.Key.Key_B:
            self.parent_toggle("bold")
            event.accept()
            return
        if ctrl and not shift and not alt and key == Qt.Key.Key_U:
            self.parent_toggle("underline")
            event.accept()
            return
        super().keyPressEvent(event)

    def _takes_format_shortcut(self, event: QKeyEvent) -> bool:
        if event.matches(QKeySequence.StandardKey.Bold):
            return True
        underline = getattr(QKeySequence.StandardKey, "Underline", None)
        if underline is not None and event.matches(underline):
            return True
        mods = event.modifiers()
        ctrl = bool(mods & Qt.KeyboardModifier.ControlModifier)
        shift = bool(mods & Qt.KeyboardModifier.ShiftModifier)
        alt = bool(mods & Qt.KeyboardModifier.AltModifier)
        return ctrl and not shift and not alt and event.key() == Qt.Key.Key_U

    def event(self, event) -> bool:  # noqa: N802 - Qt override
        if (
            event.type() == QEvent.Type.ShortcutOverride
            and isinstance(event, QKeyEvent)
            and self._takes_format_shortcut(event)
        ):
            event.accept()
            return True
        return super().event(event)

    def canInsertFromMimeData(self, source: QMimeData) -> bool:  # noqa: N802
        if source.hasFormat(CLIP_MIME) or mime_has_picture(source) or attachment_paths(source):
            return True
        return bool(super().canInsertFromMimeData(source))

    def dragEnterEvent(self, event: QDragEnterEvent) -> None:  # noqa: N802
        mime = event.mimeData()
        if attachment_paths(mime) or image_file_paths(mime):
            event.acceptProposedAction()
            return
        super().dragEnterEvent(event)

    def dragMoveEvent(self, event: QDragEnterEvent) -> None:  # noqa: N802
        mime = event.mimeData()
        if attachment_paths(mime) or image_file_paths(mime):
            event.acceptProposedAction()
            return
        super().dragMoveEvent(event)

    def dropEvent(self, event: QDropEvent) -> None:  # noqa: N802
        mime = event.mimeData()
        files = attachment_paths(mime)
        pictures = image_file_paths(mime)
        if files or pictures:
            window = self.window()
            if isinstance(window, NoteWindow):
                self.setTextCursor(self.cursorForPosition(event.position().toPoint()))
                if files:
                    window.insert_attachment_paths(files)
                if pictures:
                    window.add_image_files(pictures)
                event.acceptProposedAction()
                return
        super().dropEvent(event)

    def createMimeDataFromSelection(self) -> QMimeData:  # noqa: N802 - Qt override
        cursor = self.textCursor()
        if not cursor.hasSelection():
            return super().createMimeDataFromSelection()
        temp = QTextDocument()
        ensure_attachment_handler(temp)
        ensure_picture_handler(temp)
        QTextCursor(temp).insertFragment(cursor.selection())
        if not chip_ids_in_document(temp) and not picture_ids_in_document(temp):
            return super().createMimeDataFromSelection()
        markup = dump_markup(temp)
        items = files_for_markup(self._files, markup)
        pictures = pictures_for_markup(self._pictures, markup)
        # Qt's own selection mime keeps the chip object alive and crashes on
        # quit. Build a fresh value: readable text, plus the file bytes.
        shown = document_plain(temp)
        escaped = (
            shown.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace("\n", "<br/>")
        )
        carried = QMimeData()
        carried.setText(shown)
        carried.setHtml(f"<p>{escaped}</p>")
        carried.setData(CLIP_MIME, QByteArray(encode_note_clip(markup, items, pictures)))
        return carried

    def wheelEvent(self, event) -> None:  # noqa: N802 - Qt override
        if event.modifiers() & Qt.KeyboardModifier.ControlModifier:
            steps = event.angleDelta().y()
            if abs(steps) >= 40:
                self.fontStepRequested.emit(1 if steps > 0 else -1)
            event.accept()
            return
        super().wheelEvent(event)

    def _try_dash_bullet(self) -> bool:
        cursor = self.textCursor()
        if cursor.hasSelection():
            return False
        block = cursor.block()
        if block.textList() is not None:
            return False
        if block.text() != "-" or cursor.positionInBlock() != 1:
            return False
        cursor.beginEditBlock()
        try:
            cursor.movePosition(QTextCursor.MoveOperation.StartOfBlock)
            cursor.movePosition(
                QTextCursor.MoveOperation.EndOfBlock,
                QTextCursor.MoveMode.KeepAnchor,
            )
            cursor.removeSelectedText()
            toggle_bullet_block(cursor.block())
        finally:
            cursor.endEditBlock()
        return True

    def insertFromMimeData(self, source: QMimeData) -> None:  # noqa: N802 - Qt override
        if source.hasFormat(CLIP_MIME):
            markup, items, pictures = decode_note_clip(source.data(CLIP_MIME))
            window = self.window()
            names = {file_id: name for file_id, name, _data in items}
            if isinstance(window, NoteWindow):
                window.remember_files(items)
                window.remember_pictures(pictures)
                names = {**self.file_names(), **names}
            else:
                self.add_picture_bytes(pictures)
            cursor = self.textCursor()
            cursor.beginEditBlock()
            try:
                if cursor.hasSelection():
                    cursor.removeSelectedText()
                size = window.font_size if isinstance(window, NoteWindow) else DEFAULT_FONT_SIZE
                insert_markup(cursor, markup, names, size)
            finally:
                cursor.endEditBlock()
            self.setTextCursor(cursor)
            return
        image = qimage_from_mime(source)
        if image is not None:
            window = self.window()
            if isinstance(window, NoteWindow):
                window.add_clipboard_image(image)
            return
        files = attachment_paths(source)
        pictures = image_file_paths(source)
        if files or pictures:
            window = self.window()
            if isinstance(window, NoteWindow):
                if files:
                    window.insert_attachment_paths(files)
                if pictures:
                    window.add_image_files(pictures)
            return
        cursor = self.textCursor()
        start = cursor.selectionStart() if cursor.hasSelection() else cursor.position()
        edit = self.textCursor()
        edit.beginEditBlock()
        try:
            super().insertFromMimeData(source)
            end = self.textCursor().position()
            sanitize_range(self.document(), start, end)
        finally:
            edit.endEditBlock()

    def contextMenuEvent(self, event: QContextMenuEvent) -> None:  # noqa: N802
        menu = self.context_menu_at(event.pos())
        menu.exec(event.globalPos())
        menu.deleteLater()

    def context_menu_at(self, pos) -> QMenu:
        """The right-click menu. Open link is first when pos is on a web address."""
        picture = self.picture_fragment(pos)
        window = self.window()
        if picture is not None and isinstance(window, NoteWindow):
            menu = QMenu(self)
            menu.addAction("Remove", lambda: window.remove_picture_at(pos))
            return menu
        identity = self.chip_at(pos)
        if identity is not None and isinstance(window, NoteWindow):
            menu = QMenu(self)
            file_id = identity[0]
            menu.addAction("Open", lambda: window.open_file(file_id))
            menu.addAction("Save as", lambda: window.save_file(file_id))
            menu.addAction("Remove", lambda: window.remove_chip_at(pos))
            return menu
        menu = self.createStandardContextMenu()
        url = self.link_at(pos)
        if url:
            open_link = menu.addAction(
                "Open link", lambda checked=False, target=url: self._open_url(target)
            )
            first = menu.actions()[0] if menu.actions() else None
            if first is not None and first is not open_link:
                menu.removeAction(open_link)
                menu.insertAction(first, open_link)
        menu.addSeparator()
        self.add_edit_actions(menu)
        return menu

    def add_edit_actions(self, menu: QMenu) -> None:
        """Right-click actions. Shortcuts are shown, and the window already handles the keys."""
        window = self.window()
        if isinstance(window, NoteWindow):
            menu.addAction(window.pin_label(), lambda: window.toggle_pinned())
            menu.addAction("Save as TXT", window.export_txt)
            menu.addAction("Save as PDF", window.export_pdf)
            menu.addAction("Attach file", window.attach_file)
        for label, shortcut, slot in (
            ("Bold", "Ctrl+B", lambda: self.parent_toggle("bold")),
            ("Italic", "Ctrl+I", lambda: self.parent_toggle("italic")),
            ("Underline", "Ctrl+U", lambda: self.parent_toggle("underline")),
            ("Bullet", "Ctrl+Shift+L", lambda: self.parent_toggle("bullet")),
            ("Indent", "Ctrl+]", lambda: self.indentRequested.emit(1)),
            ("Outdent", "Ctrl+[", lambda: self.indentRequested.emit(-1)),
        ):
            action = menu.addAction(label, slot)
            action.setShortcut(QKeySequence(shortcut))
            action.setShortcutVisibleInContextMenu(True)

    def parent_toggle(self, kind: str) -> None:
        window = self.window()
        if isinstance(window, NoteWindow):
            if kind == "bold":
                window.toggle_bold()
            elif kind == "italic":
                window.toggle_italic()
            elif kind == "underline":
                window.toggle_underline()
            elif kind == "bullet":
                window.toggle_bullet()


# --- window -----------------------------------------------------------------


def tool_stylesheet(chrome: str, hover: str, pressed: str) -> str:
    return f"""
        QToolButton {{
            background: transparent;
            color: {chrome};
            border: 1px solid transparent;
            border-radius: 4px;
            padding: 0px 3px;
            font-size: 12px;
        }}
        QToolButton:hover {{ background: {hover}; }}
        QToolButton:pressed {{ background: {pressed}; }}
        QToolButton:checked {{
            background: {pressed};
            border: 1px solid {chrome};
        }}
        QToolButton::menu-indicator {{ image: none; width: 0px; }}
    """


def pin_icon(ink: str) -> QIcon:
    pixmap = QPixmap(16, 16)
    pixmap.fill(Qt.GlobalColor.transparent)
    painter = QPainter(pixmap)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    color = QColor(ink)
    painter.setPen(QPen(color, 1.7, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
    painter.setBrush(color)
    painter.drawEllipse(3, 1, 10, 10)
    painter.drawLine(8, 10, 8, 15)
    painter.end()
    return QIcon(pixmap)


def swatch_icon(fill: str, letter: str | None = None, ink: str | None = None) -> QIcon:
    pixmap = QPixmap(20, 20)
    pixmap.fill(Qt.GlobalColor.transparent)
    painter = QPainter(pixmap)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    painter.setPen(QPen(QColor(contrast_hex(fill)), 1.4))
    painter.setBrush(QColor(fill))
    painter.drawRoundedRect(1, 1, 18, 18, 3, 3)
    if letter:
        painter.setPen(QColor(ink or contrast_hex(fill)))
        font = painter.font()
        font.setBold(True)
        font.setPointSize(9)
        painter.setFont(font)
        painter.drawText(pixmap.rect(), Qt.AlignmentFlag.AlignCenter, letter)
    painter.end()
    return QIcon(pixmap)


def note_icon() -> QIcon:
    icon = QIcon()
    renderer = QSvgRenderer(str(ICON_SVG))
    if renderer.isValid():
        for size in (16, 22, 32, 48, 64, 128, 256):
            pixmap = QPixmap(size, size)
            pixmap.fill(Qt.GlobalColor.transparent)
            painter = QPainter(pixmap)
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            renderer.render(painter)
            painter.end()
            icon.addPixmap(pixmap)
        return icon
    for size in (16, 22, 32, 48, 64, 128, 256):
        icon.addPixmap(draw_note_pixmap(size))
    return icon


def how_it_works_png_candidates() -> list[Path]:
    """Places the how-it-works diagram may live, source tree first."""
    paths = [
        APP_DIR / "docs" / "diagrams" / HOW_IT_WORKS_PNG,
        APP_DIR / HOW_IT_WORKS_PNG,
    ]
    appdir = os.environ.get("APPDIR", "").strip()
    if appdir and Path(appdir).is_absolute():
        root = Path(appdir)
        paths.extend(
            [
                root / "opt" / "app" / "docs" / "diagrams" / HOW_IT_WORKS_PNG,
                root / "opt" / "app" / HOW_IT_WORKS_PNG,
            ]
        )
    return paths


def find_how_it_works_png() -> Path | None:
    for path in how_it_works_png_candidates():
        try:
            if path.is_file():
                return path
        except OSError:
            continue
    return None


def help_markdown_text() -> str:
    """The Help guide, from HELP.md when that file is beside the app."""
    try:
        text = HELP_MD.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        text = (
            "# gStone Sticky Notes - Help\n\n"
            "Your notes stay on this computer and nothing is sent anywhere.\n\n"
            "Type on a note. It saves as you type, and it opens in the same place next time.\n\n"
            f"Bugs and ideas: {FEEDBACK_ADDRESS}\n"
        )
    diagram_image = f"](docs/diagrams/{HOW_IT_WORKS_PNG})"
    lines = []
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("![") and stripped.endswith(diagram_image):
            continue
        lines.append(line)
    return "\n".join(lines).strip() + "\n"


def draw_note_pixmap(size: int) -> QPixmap:
    pixmap = QPixmap(size, size)
    pixmap.fill(Qt.GlobalColor.transparent)
    painter = QPainter(pixmap)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    margin = max(2, size // 8)
    radius = size / 6
    painter.setPen(QPen(QColor(58, 52, 40, 90), max(1.0, size / 48)))
    painter.setBrush(QColor(DEFAULT_BG))
    painter.drawRoundedRect(
        margin,
        margin,
        size - 2 * margin,
        size - 2 * margin,
        radius,
        radius,
    )
    painter.setPen(
        QPen(
            QColor("#3A3428"),
            max(1.6, size / 22),
            Qt.PenStyle.SolidLine,
            Qt.PenCapStyle.RoundCap,
        )
    )
    left = int(size * 0.30)
    right = int(size * 0.70)
    for index, y_factor in enumerate((0.40, 0.54, 0.68)):
        y = int(size * y_factor)
        line_right = right if index < 2 else int(size * 0.55)
        painter.drawLine(left, y, line_right, y)
    painter.end()
    return pixmap


def screen_area_for_point(
    x: int, y: int, areas: list[tuple[int, int, int, int]]
) -> tuple[int, int, int, int] | None:
    """The screen area that contains the point, or the nearest area."""
    px, py = int(x), int(y)
    for area in areas:
        ax, ay, aw, ah = area
        if ax <= px < ax + aw and ay <= py < ay + ah:
            return area
    if not areas:
        return None
    return min(areas, key=lambda area: _gap_to_area(px, py, 1, 1, *area))


class FittingMenu(QMenu):
    """A menu that stays inside the screen, with the note list able to shrink."""

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self._fitting = False

    def showEvent(self, event) -> None:  # noqa: N802 - Qt override
        super().showEvent(event)
        if self._fitting:
            return
        self._fitting = True
        try:
            self.fit_on_screen()
        finally:
            self._fitting = False

    def _note_anchor(self) -> QPoint | None:
        parent = self.parentWidget()
        if not isinstance(parent, NoteWindow):
            return None
        return parent.mapToGlobal(parent.rect().center())

    def fit_on_screen(self) -> None:
        anchor = self._note_anchor()
        screen = QApplication.screenAt(anchor) if anchor is not None else None
        if screen is None:
            screen = QApplication.screenAt(self.frameGeometry().center())
        if screen is None:
            screen = self.screen() or QApplication.primaryScreen()
        if screen is None:
            return
        area = screen.availableGeometry()
        listing = self.findChild(QListWidget, "noteList")
        hint = self.sizeHint()
        if listing is not None and hint.height() > area.height():
            overflow = hint.height() - area.height()
            row = int(getattr(listing, "_gsn_row_h", 0) or listing.fontMetrics().height() + 8)
            listing.setFixedHeight(max(row, listing.height() - overflow))
            hint = self.sizeHint()
        width = min(max(hint.width(), 1), max(1, area.width()))
        height = min(max(hint.height(), 1), max(1, area.height()))
        self.setMaximumWidth(max(1, area.width()))
        self.setMaximumHeight(max(1, area.height()))
        self.resize(width, height)
        frame = self.frameGeometry()
        x = frame.x()
        y = frame.y()
        if x + width > area.x() + area.width():
            x = area.x() + area.width() - width
        if y + height > area.y() + area.height():
            y = area.y() + area.height() - height
        x = max(area.x(), x)
        y = max(area.y(), y)
        if x != frame.x() or y != frame.y():
            self.move(x, y)


class NoteWindow(QMainWindow):
    def __init__(self, note: Note, controller: "Controller") -> None:
        super().__init__()
        self.controller = controller
        self.db = controller.db
        self.note_id = note.id
        self.bg = note.bg_color
        self.fg = note.text_color
        self.font_size = note.font_size
        self._deleted = False
        self._ready = False
        self._saving = False
        self._applying_remote = False
        self._saved_body = ""
        self._geo = (0, 0, note.width, note.height)
        self._slid = False
        self._placing = False
        self._home: tuple[int, int, int, int] | None = None
        self._clamped_at: tuple[int, int, int, int] | None = None
        self._fresh_name = False
        self.source = note.source or APP_SOURCE

        self.setObjectName("stickyNote")
        self.setWindowIcon(controller.icon)
        self.setMinimumSize(MIN_WIDTH, MIN_HEIGHT)
        self.resize(note.width, note.height)

        self.editor = NoteEditor()
        self.editor.editingActivity.connect(self._on_activity)
        self.editor.editingFinished.connect(lambda: self.save_body(show_status=True))
        self.editor.indentRequested.connect(self.change_indent)
        self.editor.fontStepRequested.connect(self.change_font_size)

        self.status = QLabel("")
        self.status.setObjectName("saveState")
        self.status.setFixedWidth(46)
        self.status.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)

        self._build_bar()
        central = QWidget()
        central.setObjectName("noteBody")
        layout = QVBoxLayout(central)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(0)
        layout.addWidget(self.bar)
        layout.addWidget(self.editor, 1)
        self.setCentralWidget(central)
        self._image_blob = note.images
        self._attach_blob = note.attachments
        self.editor.set_files(attachment_map(note.attachments))
        self.editor.set_pictures(unpack_image_items(note.images))

        self._geo_timer = QTimer(self)
        self._geo_timer.setSingleShot(True)
        self._geo_timer.setInterval(GEOMETRY_AFTER_MS)
        self._geo_timer.timeout.connect(self.save_geometry)
        self._saved_timer = QTimer(self)
        self._saved_timer.setSingleShot(True)
        self._saved_timer.setInterval(SAVED_LABEL_MS)
        self._saved_timer.timeout.connect(self._clear_status)

        self._shortcuts()
        self.set_body(note.body)
        self.apply_pin(note.pinned, persist=False)
        self.apply_colors()
        self.apply_mark(note)
        self._fit_toolbar()
        self._place(note)
        self._geo = (self.x(), self.y(), self.width(), self.height())

    def _build_bar(self) -> None:
        self.bar = QWidget()
        self.bar.setObjectName("noteBar")
        row = QHBoxLayout(self.bar)
        row.setContentsMargins(4, 3, 4, 3)
        row.setSpacing(1)

        self.bold_button = self._button(
            "B",
            "Bold (Ctrl+B). Select text to change words already written.",
            self.toggle_bold,
        )
        bold_font = self.bold_button.font()
        bold_font.setBold(True)
        self.bold_button.setFont(bold_font)

        self.italic_button = self._button(
            "I",
            "Italic (Ctrl+I). Select text to change words already written.",
            self.toggle_italic,
        )
        italic_font = self.italic_button.font()
        italic_font.setItalic(True)
        self.italic_button.setFont(italic_font)

        self.bg_button = self._button("", "Note color", self.choose_background)
        self.fg_button = self._button("", "Text color", self.choose_text_color)
        self.bg_button.setIconSize(self.bg_button.iconSize())
        self.pin_button = self._button("", "Keep on top", self._on_pin)
        self.pin_button.setCheckable(True)
        self.pin_button.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonIconOnly)

        self.notes_menu = FittingMenu(self)
        self.notes_menu.aboutToShow.connect(lambda: self.controller.fill_menu(self.notes_menu, self))
        menu_button = self._button("All", "All notes", None)
        menu_button.setMenu(self.notes_menu)
        menu_button.setPopupMode(QToolButton.ToolButtonPopupMode.InstantPopup)

        buttons = [
            self._button("+", "New note (Ctrl+N)", lambda _checked=False: self.controller.new_note(self)),
            self._button("−", "Delete note", self.delete_current),
            self.bold_button,
            self.italic_button,
            self._button(
                "•",
                "Bullet (Ctrl+Shift+L). Type - then Space at the start of a line.",
                self.toggle_bullet,
            ),
            self._button("«", "Outdent (Ctrl+[ or Shift+Tab)", lambda _checked=False: self.change_indent(-1)),
            self._button("»", "Indent (Ctrl+] or Tab)", lambda _checked=False: self.change_indent(1)),
            self._button("A−", "Smaller text (Ctrl+Minus, or hold Ctrl and scroll)", lambda _checked=False: self.change_font_size(-1)),
            self._button("A+", "Larger text (Ctrl+Plus, or hold Ctrl and scroll)", lambda _checked=False: self.change_font_size(1)),
            self.bg_button,
            self.fg_button,
            self.pin_button,
            menu_button,
        ]
        self.tools = buttons
        for button in buttons:
            row.addWidget(button)
        row.addStretch(1)
        self.mark = QLabel("")
        self.mark.setObjectName("noteMark")
        self.mark.setVisible(False)
        row.addWidget(self.mark)
        row.addWidget(self.status)

    def _button(self, text: str, tip: str, slot) -> QToolButton:
        button = QToolButton()
        button.setText(text)
        button.setToolTip(tip)
        button.setAccessibleName(tip)
        button.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        button.setAutoRaise(True)
        button.setSizePolicy(QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Fixed)
        if slot is not None:
            button.clicked.connect(slot)
        return button

    def _shortcuts(self) -> None:
        bindings = (
            ("Ctrl+N", lambda: self.controller.new_note(self)),
            ("Ctrl+B", self.toggle_bold),
            ("Ctrl+I", self.toggle_italic),
            ("Ctrl+U", self.toggle_underline),
            ("Ctrl+Shift+L", self.toggle_bullet),
            ("Ctrl+]", lambda: self.change_indent(1)),
            ("Ctrl+[", lambda: self.change_indent(-1)),
            ("Ctrl++", lambda: self.change_font_size(1)),
            ("Ctrl+=", lambda: self.change_font_size(1)),
            ("Ctrl+-", lambda: self.change_font_size(-1)),
            ("Ctrl+0", self.reset_font_size),
            ("Ctrl+W", self.close),
            ("Ctrl+Q", self.controller.quit),
        )
        for sequence, slot in bindings:
            shortcut = QShortcut(QKeySequence(sequence), self)
            shortcut.setContext(Qt.ShortcutContext.WindowShortcut)
            shortcut.activated.connect(slot)

    def _fit_toolbar(self) -> None:
        needed = self.bar.sizeHint().width()
        if needed > self.minimumWidth():
            self.setMinimumWidth(needed)

    def _clear_status(self) -> None:
        if isValid(self):
            self.status.clear()

    def _place(self, note: Note) -> None:
        width = max(note.width, self.minimumWidth())
        height = max(note.height, self.minimumHeight())
        self._home = None
        if note.x is None or note.y is None:
            step = len(self.controller.windows) + len(self.controller.hidden)
            x, y = self.controller.cascade_origin(step)
            stored = None
        else:
            x, y = note.x, note.y
            stored = (int(note.x), int(note.y), int(note.width), int(note.height))
            self._home = stored
        clamped = clamp_to_screen(x, y, width, height)
        self._slid = stored is not None and (clamped[0], clamped[1]) != (stored[0], stored[1])
        self._clamped_at = clamped
        self._placing = True
        try:
            self.resize(clamped[2], clamped[3])
            self.move(clamped[0], clamped[1])
        finally:
            self._placing = False

    def enable_name_hint(self) -> None:
        """Faded Note Name, and a bold first line, for a note that was just created."""
        if not configured_note_name_hint():
            return
        self._fresh_name = True
        self.editor._name_hint = True
        fmt = note_typing_format(self.font_size)
        fmt.setFontWeight(QFont.Weight.Bold)
        self.editor.setCurrentCharFormat(fmt)
        self.editor.viewport().update()

    def _database_open(self) -> bool:
        return not getattr(self.db, "closed", False)

    def _reopen_database(self) -> bool:
        """Open the notes file that was working. False when that cannot be done."""
        path = getattr(self.db, "path", None)
        if not isinstance(path, Path):
            return False
        if self._database_open():
            return True
        try:
            self.db = Database(path)
        except (sqlite3.Error, OSError):
            return False
        self._closed_warned = False
        return self._database_open()

    def _warn_database_closed(self) -> None:
        if getattr(self, "_closed_warned", False):
            return
        self._closed_warned = True
        self.editor.stop_idle()
        self.status.setText("Error")
        QMessageBox.warning(self, APP_TITLE, CLOSED_DATABASE_WARNING)

    def restore_home_if_visible(self) -> None:
        """Put a note back when the screen it was on is available again."""
        if not self._slid or self._home is None or not isValid(self):
            return
        x, y, width, height = self._home
        if not _point_on_a_screen(x, y):
            return
        self._placing = True
        try:
            self.resize(max(width, self.minimumWidth()), max(height, self.minimumHeight()))
            self.move(x, y)
        finally:
            self._placing = False
        self._slid = False
        self._geo = (self.x(), self.y(), self.width(), self.height())
        self._clamped_at = self._geo

    def apply_colors(self) -> None:
        chrome = contrast_hex(self.bg)
        dark = chrome == "#FFFFFF"
        hover = "rgba(255,255,255,0.18)" if dark else "rgba(0,0,0,0.08)"
        pressed = "rgba(255,255,255,0.30)" if dark else "rgba(0,0,0,0.16)"
        border = "rgba(255,255,255,0.28)" if dark else "rgba(0,0,0,0.14)"
        self.bar.setStyleSheet(
            f"QWidget#noteBar {{ background: {self.bg}; border-bottom: 1px solid {border}; }}"
        )
        self.editor.setStyleSheet(
            f"""
            QTextEdit {{
                background: {self.bg};
                color: {self.fg};
                font-size: {self.font_size}pt;
                border: none;
                selection-background-color: #8FB4E8;
                selection-color: #000000;
            }}
            """
        )
        palette = self.palette()
        palette.setColor(QPalette.ColorRole.Window, QColor(self.bg))
        self.setPalette(palette)
        self.setAutoFillBackground(True)
        editor_palette = self.editor.palette()
        editor_palette.setColor(QPalette.ColorRole.Base, QColor(self.bg))
        editor_palette.setColor(QPalette.ColorRole.Text, QColor(self.fg))
        self.editor.setPalette(editor_palette)
        self.editor.set_link_color(LINK_LIGHT if chrome == "#000000" else LINK_DARK)
        font = note_font(self.font_size)
        self.editor.setFont(font)
        self.editor.document().setDefaultFont(font)
        self._update_font_buttons()
        sheet = tool_stylesheet(chrome, hover, pressed)
        for button in self.tools:
            button.setStyleSheet(sheet)
        bold_font = self.bold_button.font()
        bold_font.setBold(True)
        self.bold_button.setFont(bold_font)
        italic_font = self.italic_button.font()
        italic_font.setItalic(True)
        self.italic_button.setFont(italic_font)
        self.status.setStyleSheet(
            f"color: {chrome}; background: transparent; font-size: 11px;"
        )
        self.mark.setStyleSheet(
            f"color: {chrome}; background: transparent; font-size: 11px; padding-left: 6px;"
        )
        self.bg_button.setIcon(swatch_icon(self.bg))
        self.fg_button.setIcon(swatch_icon(self.bg, "A", self.fg))
        self._sync_pin_button()
        for button in (self.bg_button, self.fg_button):
            button.setToolButtonStyle(Qt.ToolButtonStyle.ToolButtonIconOnly)
            button.setIconSize(button.iconSize())

    def add_clipboard_image(self, image: QImage) -> None:
        """Insert a picture at the text cursor. The layout keeps its height."""
        png, reason = png_from_qimage(image)
        if png is None:
            QMessageBox.warning(self, APP_TITLE, reason)
            return
        count = len(set(picture_ids_in_document(self.editor.document())))
        refusal = picture_refusal(count, len(png))
        if refusal:
            QMessageBox.warning(self, APP_TITLE, refusal)
            return
        loaded = QImage()
        if not loaded.loadFromData(png, "PNG") or loaded.isNull():
            QMessageBox.warning(self, APP_TITLE, "That picture could not be saved.")
            return
        taken = set(self.editor._pictures)
        pic_id = new_attachment_id(taken)
        self.editor.add_picture_bytes([(pic_id, png)])
        cursor = self.editor.textCursor()
        cursor.beginEditBlock()
        try:
            if cursor.hasSelection():
                cursor.removeSelectedText()
            plain = note_typing_format(self.font_size)
            cursor.insertText(OBJECT_CHAR, picture_char_format(pic_id, self.font_size))
            cursor.setCharFormat(plain)
        finally:
            cursor.endEditBlock()
        self.editor.setTextCursor(cursor)
        self.editor.setCurrentCharFormat(note_typing_format(self.font_size))
        self.save_body(show_status=True)

    def add_image_files(self, paths: list[Path]) -> None:
        for path in paths:
            image = QImage(str(path))
            if image.isNull():
                QMessageBox.warning(self, APP_TITLE, f"Could not read {path.name} as a picture.")
                continue
            self.add_clipboard_image(image)

    def remove_picture_at(self, pos) -> None:
        fragment = self.editor.picture_fragment(pos)
        if fragment is None:
            return
        start = fragment.position()
        cursor = self.editor.textCursor()
        cursor.beginEditBlock()
        try:
            cursor.setPosition(start)
            cursor.setPosition(start + fragment.length(), QTextCursor.MoveMode.KeepAnchor)
            cursor.removeSelectedText()
            cursor.setCharFormat(note_typing_format(self.font_size))
        finally:
            cursor.endEditBlock()
        self.editor.setTextCursor(cursor)
        self.editor.setCurrentCharFormat(note_typing_format(self.font_size))
        self.save_body(show_status=True)

    def attachment_count(self) -> int:
        return len(set(MARK_RE.findall(dump_markup(self.editor.document()))))

    def remember_files(self, items: list[tuple[str, str, bytes]]) -> None:
        for file_id, name, data in items:
            if re.fullmatch(r"[0-9a-f]{8}", file_id):
                self.editor._files[file_id] = (attachment_name(name), data)

    def remember_pictures(self, items: list[tuple[str, bytes]]) -> None:
        self.editor.add_picture_bytes(items)

    def insert_attachment_paths(self, paths: list[Path]) -> None:
        files = dict(self.editor._files)
        taken = set(files)
        count = self.attachment_count()
        added: list[tuple[str, str]] = []
        for path in paths:
            try:
                data = path.read_bytes()
            except OSError as err:
                QMessageBox.warning(self, APP_TITLE, f"Could not read {path.name}.\n\n{err}")
                continue
            reason = attachment_refusal(path.name, len(data), count)
            if reason:
                QMessageBox.warning(self, APP_TITLE, reason)
                continue
            file_id = new_attachment_id(taken)
            taken.add(file_id)
            name = attachment_name(path.name)
            files[file_id] = (name, data)
            added.append((file_id, name))
            count += 1
        if not added:
            return
        self.editor._files = files
        cursor = self.editor.textCursor()
        cursor.beginEditBlock()
        try:
            if cursor.hasSelection():
                cursor.removeSelectedText()
            plain = note_typing_format(self.font_size)
            for file_id, name in added:
                cursor.insertText(OBJECT_CHAR, chip_char_format(file_id, name, self.font_size))
                cursor.setCharFormat(plain)
        finally:
            cursor.endEditBlock()
        self.editor.setTextCursor(cursor)
        self.editor.setCurrentCharFormat(note_typing_format(self.font_size))
        self.save_body(show_status=True)

    def attach_file(self) -> None:
        picked, _selected = QFileDialog.getOpenFileName(
            self,
            "Attach file",
            str(Path.home() / "Documents"),
            "Text and PDF (*.txt *.pdf)",
        )
        if picked:
            self.insert_attachment_paths([Path(picked)])

    def _file_bytes(self, file_id: str) -> tuple[str, bytes] | None:
        item = self.editor._files.get(file_id)
        if item is not None:
            return item
        return attachment_map(self._attach_blob).get(file_id)

    def open_file(self, file_id: str) -> None:
        item = self._file_bytes(file_id)
        if item is None:
            return
        name, data = item
        try:
            path = write_attachment_temp(name, data)
        except OSError as err:
            QMessageBox.warning(self, APP_TITLE, str(err))
            return
        if not open_attachment_file(path):
            QMessageBox.information(self, APP_TITLE, OPEN_FAIL_TEXT)

    def save_file(self, file_id: str) -> None:
        item = self._file_bytes(file_id)
        if item is None:
            return
        name, data = item
        picked, _selected = QFileDialog.getSaveFileName(
            self,
            "Save as",
            str(Path.home() / "Documents" / name),
            "Text and PDF (*.txt *.pdf)",
        )
        if not picked:
            return
        try:
            Path(picked).write_bytes(data)
        except OSError as err:
            QMessageBox.warning(self, APP_TITLE, str(err))

    def remove_chip_at(self, pos) -> None:
        fragment = self.editor.chip_fragment(pos)
        if fragment is None:
            return
        start = fragment.position()
        cursor = self.editor.textCursor()
        cursor.beginEditBlock()
        try:
            cursor.setPosition(start)
            cursor.setPosition(start + fragment.length(), QTextCursor.MoveMode.KeepAnchor)
            cursor.removeSelectedText()
        finally:
            cursor.endEditBlock()
        self.editor.setTextCursor(cursor)
        self.save_body(show_status=True)

    def export_txt(self) -> None:
        shown = document_plain(self.editor.document())
        picked, _selected = QFileDialog.getSaveFileName(
            self,
            "Save as TXT",
            str(Path.home() / "Documents" / f"{export_stem(shown)}.txt"),
            "Text (*.txt)",
        )
        if not picked:
            return
        dest = Path(picked)
        if dest.suffix.lower() != ".txt":
            dest = dest.with_suffix(".txt")
        try:
            write_note_txt(shown, dest)
        except OSError as err:
            QMessageBox.warning(self, APP_TITLE, str(err))

    def export_pdf(self) -> None:
        shown = document_plain(self.editor.document())
        picked, _selected = QFileDialog.getSaveFileName(
            self,
            "Save as PDF",
            str(Path.home() / "Documents" / f"{export_stem(shown)}.pdf"),
            "PDF (*.pdf)",
        )
        if not picked:
            return
        dest = Path(picked)
        if dest.suffix.lower() != ".pdf":
            dest = dest.with_suffix(".pdf")
        try:
            write_note_pdf(self.editor.document(), dest)
        except OSError as err:
            QMessageBox.warning(self, APP_TITLE, str(err))

    def set_body(self, markup: str) -> None:
        self.editor.set_guard(True)
        try:
            load_markup(self.editor.document(), markup, self.font_size, self.editor.file_names())
            cursor = self.editor.textCursor()
            cursor.movePosition(QTextCursor.MoveOperation.Start)
            self.editor.setTextCursor(cursor)
            self._saved_body = dump_markup(self.editor.document())
            self.setWindowTitle(APP_TITLE)
        finally:
            self.editor.set_guard(False)

    def is_dirty(self) -> bool:
        if self._deleted or not self._ready:
            return False
        if self.editor.pending_save():
            return True
        return dump_markup(self.editor.document()) != self._saved_body

    def apply_mark(self, note: Note) -> None:
        self.source = note.source or APP_SOURCE
        parts: list[str] = []
        if self.source.lower() not in QUIET_SOURCES:
            parts.append(f"from {self.source}")
        if configured_word_tags() and note.for_bot and note.status == "open":
            parts.append(f"for {note.for_bot}")
        text = ", ".join(parts)
        self.mark.setText(text)
        self.mark.setVisible(bool(text))
        if text:
            self.mark.setMinimumWidth(self.mark.sizeHint().width())
            self._fit_toolbar()

    def apply_remote(self, note: Note) -> None:
        if self._deleted or self.is_dirty():
            return
        files_changed = note.attachments != self._attach_blob
        if files_changed:
            self._attach_blob = note.attachments
            self.editor.set_files(attachment_map(note.attachments))
        images_changed = note.images != self._image_blob
        if images_changed:
            self._image_blob = note.images
            self.editor.set_pictures(unpack_image_items(note.images))
        if note.body != self._saved_body or files_changed or images_changed:
            self.set_body(note.body)
        self.bg = note.bg_color
        self.fg = note.text_color
        self.font_size = note.font_size
        self.apply_colors()
        if bool(note.pinned) != bool(self.windowFlags() & Qt.WindowType.WindowStaysOnTopHint):
            self.apply_pin(note.pinned, persist=False)
        self.apply_mark(note)
        if note.x is None or note.y is None:
            return
        if self.isActiveWindow() or self._geo_timer.isActive():
            return
        x, y, width, height = clamp_to_screen(note.x, note.y, note.width, note.height)
        if (x, y, width, height) == (self.x(), self.y(), self.width(), self.height()):
            self._geo = (x, y, width, height)
            return
        self._applying_remote = True
        try:
            self.resize(width, height)
            self.move(x, y)
            self._geo = (self.x(), self.y(), self.width(), self.height())
        finally:
            self._applying_remote = False

    def reload_if_clean(self) -> None:
        note = self.db.get(self.note_id)
        if note is None:
            return
        self.apply_remote(self.db.classify_if_unset(note))

    def _on_activity(self) -> None:
        if not isValid(self):
            return
        self._saved_timer.stop()
        self.status.clear()
        if not self._saving:
            self.setWindowTitle(APP_TITLE)

    def toggle_bold(self) -> None:
        cursor = self.editor.textCursor()
        bold = not self._typing_is_bold()
        fmt = QTextCharFormat()
        fmt.setFontWeight(QFont.Weight.Bold if bold else QFont.Weight.Normal)
        if cursor.hasSelection():
            restyle_selection(cursor, fmt)
        else:
            typing = typing_format(self.editor.currentCharFormat())
            typing.setFontWeight(QFont.Weight.Bold if bold else QFont.Weight.Normal)
            self.editor.setCurrentCharFormat(typing)
        self.editor.setFocus()
        self.save_body(show_status=True)

    def _typing_is_bold(self) -> bool:
        cursor = self.editor.textCursor()
        if cursor.hasSelection():
            probe = QTextCursor(self.editor.document())
            probe.setPosition(min(cursor.selectionStart() + 1, self.editor.document().characterCount() - 1))
            return probe.charFormat().fontWeight() >= QFont.Weight.Bold
        return self.editor.currentCharFormat().fontWeight() >= QFont.Weight.Bold

    def toggle_italic(self) -> None:
        cursor = self.editor.textCursor()
        italic = not self._typing_is_italic()
        fmt = QTextCharFormat()
        fmt.setFontItalic(italic)
        if cursor.hasSelection():
            restyle_selection(cursor, fmt)
        else:
            typing = typing_format(self.editor.currentCharFormat())
            typing.setFontItalic(italic)
            self.editor.setCurrentCharFormat(typing)
        self.editor.setFocus()
        self.save_body(show_status=True)

    def _typing_is_italic(self) -> bool:
        cursor = self.editor.textCursor()
        if cursor.hasSelection():
            probe = QTextCursor(self.editor.document())
            probe.setPosition(min(cursor.selectionStart() + 1, self.editor.document().characterCount() - 1))
            return bool(probe.charFormat().fontItalic())
        return bool(self.editor.currentCharFormat().fontItalic())

    def toggle_underline(self) -> None:
        cursor = self.editor.textCursor()
        underline = not self._typing_is_underline()
        fmt = QTextCharFormat()
        fmt.setFontUnderline(underline)
        if cursor.hasSelection():
            restyle_selection(cursor, fmt)
        else:
            typing = typing_format(self.editor.currentCharFormat())
            typing.setFontUnderline(underline)
            self.editor.setCurrentCharFormat(typing)
        self.editor.setFocus()
        self.save_body(show_status=True)

    def _typing_is_underline(self) -> bool:
        cursor = self.editor.textCursor()
        if cursor.hasSelection():
            probe = QTextCursor(self.editor.document())
            probe.setPosition(min(cursor.selectionStart() + 1, self.editor.document().characterCount() - 1))
            return bool(probe.charFormat().fontUnderline())
        return bool(self.editor.currentCharFormat().fontUnderline())

    def toggle_bullet(self) -> None:
        edit_blocks(self.editor, toggle_bullet_block)
        self.editor.setFocus()
        self.save_body(show_status=True)

    def change_indent(self, delta: int) -> None:
        edit_blocks(self.editor, lambda block: indent_block(block, delta))
        self.editor.setFocus()
        self.save_body(show_status=True)

    def change_font_size(self, delta: int) -> None:
        self.set_font_size(self.font_size + delta)

    def reset_font_size(self) -> None:
        self.set_font_size(DEFAULT_FONT_SIZE)

    def set_font_size(self, size: int) -> None:
        size = clamp_int(size, DEFAULT_FONT_SIZE, MIN_FONT_SIZE, MAX_FONT_SIZE)
        if size == self.font_size:
            self._update_font_buttons()
            return
        self.font_size = size
        self.apply_colors()
        if self._write(lambda: self.db.update_font_size(self.note_id, size)):
            self.flash_saved()

    def _update_font_buttons(self) -> None:
        for button in self.tools:
            if button.text() == "A−":
                button.setEnabled(self.font_size > MIN_FONT_SIZE)
            elif button.text() == "A+":
                button.setEnabled(self.font_size < MAX_FONT_SIZE)

    def choose_background(self) -> None:
        color = QColorDialog.getColor(QColor(self.bg), self, "Note color")
        if not color.isValid():
            return
        self.bg = color.name().upper()
        self.apply_colors()
        self._write(lambda: self.db.update_colors(self.note_id, self.bg, self.fg))
        self.flash_saved()

    def choose_text_color(self) -> None:
        color = QColorDialog.getColor(QColor(self.fg), self, "Text color")
        if not color.isValid():
            return
        self.fg = color.name().upper()
        self.apply_colors()
        self._write(lambda: self.db.update_colors(self.note_id, self.bg, self.fg))
        self.flash_saved()

    def pin_label(self) -> str:
        if self.pin_button.isChecked():
            return "Stop keeping on top"
        return "Keep on top"

    def _sync_pin_button(self) -> None:
        label = self.pin_label()
        self.pin_button.setToolTip(label)
        self.pin_button.setAccessibleName(label)
        self.pin_button.setIcon(pin_icon(contrast_hex(self.bg)))

    def apply_pin(self, pinned: bool, *, persist: bool) -> None:
        # setWindowFlag hides the widget before it returns, so isVisible()
        # afterwards is false even when the note was on screen. Remember
        # that first, then show it again at the same place.
        was_visible = self.isVisible()
        rect = self.geometry()
        box = (rect.x(), rect.y(), rect.width(), rect.height())
        self.pin_button.blockSignals(True)
        self.pin_button.setChecked(pinned)
        self.pin_button.blockSignals(False)
        self._sync_pin_button()
        self.setWindowFlag(Qt.WindowType.WindowStaysOnTopHint, pinned)
        if was_visible:
            self.setGeometry(*box)
            self.show()
            self.raise_()
            self.activateWindow()
            QTimer.singleShot(0, lambda kept=box: self._restore_after_pin(kept))
        if persist and not self._deleted:
            self._write(lambda: self.db.update_pinned(self.note_id, pinned))

    def _restore_after_pin(self, box: tuple[int, int, int, int]) -> None:
        if not isValid(self) or self._deleted:
            return
        self.setGeometry(*box)
        if not self.isVisible():
            self.show()
        self.raise_()
        self.activateWindow()

    def _on_pin(self, pinned: bool) -> None:
        self.apply_pin(pinned, persist=True)
        self.flash_saved()

    def set_pinned(self, pinned: bool) -> None:
        self.apply_pin(pinned, persist=True)
        self.flash_saved()

    def toggle_pinned(self) -> None:
        self.set_pinned(not self.pin_button.isChecked())

    def delete_current(self) -> None:
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Warning)
        box.setWindowTitle("Delete note")
        box.setText("Delete this note permanently?")
        box.setInformativeText("It will be removed from the database.")
        box.setStandardButtons(
            QMessageBox.StandardButton.Cancel | QMessageBox.StandardButton.Yes
        )
        box.setDefaultButton(QMessageBox.StandardButton.Cancel)
        yes = box.button(QMessageBox.StandardButton.Yes)
        if yes is not None:
            yes.setText("Delete")
        if box.exec() != QMessageBox.StandardButton.Yes:
            return
        self._deleted = True
        self.editor.stop_idle()
        self._geo_timer.stop()
        try:
            self.db.delete_note(self.note_id)
        except sqlite3.Error as err:
            self._deleted = False
            QMessageBox.critical(self, "Could not delete", str(err))
            return
        self.controller.discard(self)
        self.hide()

    def save_body(self, show_status: bool) -> None:
        if not isValid(self) or self._saving or self._deleted:
            return
        if not self._database_open() and not self._reopen_database():
            self._warn_database_closed()
            return
        self._saving = True
        try:
            self.editor.stop_idle()
            body = dump_markup(self.editor.document())
            items = files_for_markup(self.editor._files, body)
            new_blob = pack_attachments(items)
            pic_items = pictures_for_markup(self.editor._pictures, body)
            new_images = pack_image_items(pic_items)
            self.setWindowTitle(APP_TITLE)
            if body == self._saved_body and new_blob == self._attach_blob and new_images == self._image_blob:
                return
            wrote = False
            for attempt in (1, 2):
                try:
                    # Keep every file byte until the body that names it is stored.
                    self._keep_file_bytes(items)
                    self._keep_picture_bytes(pic_items)
                    wrote = self.db.update_body(self.note_id, body)
                    break
                except sqlite3.Error as err:
                    closed = (not self._database_open()) or ("closed database" in str(err).lower())
                    if closed and attempt == 1 and self._reopen_database():
                        continue
                    if closed:
                        self._warn_database_closed()
                        return
                    self.status.setText("Error")
                    QMessageBox.critical(
                        self,
                        "Could not save",
                        f"The note was not written to the database.\n\n{err}",
                    )
                    return
            if not wrote:
                # The row is still there, so this is not a missing note.
                # Inserting again is what left extra empty notes behind.
                if self.db.get(self.note_id) is not None:
                    self._saved_body = body
                    self._prune_file_bytes(new_blob, items)
                    self._prune_picture_bytes(new_images, pic_items)
                    if show_status:
                        self.flash_saved()
                    return
                if not self._reinsert(body, new_blob, new_images):
                    return
            else:
                self._prune_file_bytes(new_blob, items)
                self._prune_picture_bytes(new_images, pic_items)
            self._saved_body = body
            saved = self.db.get(self.note_id)
            if saved is not None:
                self.apply_mark(saved)
            if show_status:
                self.flash_saved()
        finally:
            self._saving = False

    def _keep_file_bytes(self, items: list[tuple[str, str, bytes]]) -> None:
        kept = attachment_map(self._attach_blob)
        for file_id, name, data in items:
            kept[file_id] = (name, data)
        wide = pack_attachments([(file_id, name, data) for file_id, (name, data) in kept.items()])
        if wide == self._attach_blob:
            return
        if self.db.update_attachments(self.note_id, wide):
            self._attach_blob = wide

    def _keep_picture_bytes(self, items: list[tuple[str, bytes]]) -> None:
        kept = {pic_id: png for pic_id, png in unpack_image_items(self._image_blob) if pic_id}
        for pic_id, png in items:
            kept[pic_id] = png
        wide = pack_image_items(list(kept.items()))
        if wide == self._image_blob:
            return
        if self.db.update_images(self.note_id, wide):
            self._image_blob = wide

    def _prune_picture_bytes(self, new_blob: bytes | None, items: list[tuple[str, bytes]]) -> None:
        if new_blob != self._image_blob and not self.db.update_images(self.note_id, new_blob):
            return
        self._image_blob = new_blob
        self.editor.set_pictures(items)

    def _prune_file_bytes(self, new_blob: bytes | None, items: list[tuple[str, str, bytes]]) -> None:
        if new_blob != self._attach_blob and not self.db.update_attachments(self.note_id, new_blob):
            return
        self._attach_blob = new_blob
        self.editor.set_files({file_id: (name, data) for file_id, name, data in items})

    def _reinsert(self, body: str, attachments: bytes | None = None, images: bytes | None = None) -> bool:
        if self.isMaximized():
            rect = self.normalGeometry()
            origin_x, origin_y = rect.x(), rect.y()
            origin_w, origin_h = rect.width(), rect.height()
        else:
            origin_x, origin_y = self.x(), self.y()
            origin_w, origin_h = self.width(), self.height()
        try:
            note = self.db.create_note(
                body=body,
                x=origin_x,
                y=origin_y,
                width=origin_w,
                height=origin_h,
                bg_color=self.bg,
                text_color=self.fg,
                font_size=self.font_size,
                pinned=self.pin_button.isChecked(),
                source=self.source,
            )
        except sqlite3.Error as err:
            self.status.setText("Error")
            QMessageBox.critical(
                self,
                "Could not save",
                f"The note was not written to the database.\n\n{err}",
            )
            return False
        if attachments is not None or self._attach_blob is not None:
            try:
                self.db.update_attachments(note.id, attachments)
            except sqlite3.Error as err:
                self.status.setText("Error")
                QMessageBox.critical(
                    self,
                    "Could not save",
                    f"The note was not written to the database.\n\n{err}",
                )
                return False
        if images is not None or self._image_blob is not None:
            try:
                self.db.update_images(note.id, images)
            except sqlite3.Error as err:
                self.status.setText("Error")
                QMessageBox.critical(
                    self,
                    "Could not save",
                    f"The note was not written to the database.\n\n{err}",
                )
                return False
        old_id = self.note_id
        self.note_id = note.id
        self._attach_blob = attachments
        self._image_blob = images
        self.controller.retarget(old_id, self)
        self.apply_mark(note)
        return True

    def save_geometry(self) -> None:
        if not isValid(self) or not self._ready or self._deleted or self.isMinimized():
            return
        if not self._database_open():
            self._geo_timer.stop()
            return
        if self.isMaximized():
            rect = self.normalGeometry()
            geo = (rect.x(), rect.y(), rect.width(), rect.height())
        else:
            # x() and y() match move(). geometry() is the client area and
            # sits a few pixels away from that on X11, so saving it made
            # the note drift each time it opened.
            geo = (self.x(), self.y(), self.width(), self.height())
        if self._slid and self._clamped_at is not None:
            anchor_x, anchor_y, anchor_w, anchor_h = self._clamped_at
            moved = abs(geo[0] - anchor_x) > 8 or abs(geo[1] - anchor_y) > 8
            resized = abs(geo[2] - anchor_w) > 8 or abs(geo[3] - anchor_h) > 8
            if not moved and not resized:
                return
            # The user dragged or resized it, so this spot is the new one.
            self._slid = False
            self._home = None
        if geo == self._geo:
            return
        if not self._write(
            lambda: self.db.update_geometry(self.note_id, geo[0], geo[1], geo[2], geo[3])
        ):
            return
        self._geo = geo

    def flash_saved(self) -> None:
        self.status.setText("Saved")
        self._saved_timer.start()

    def _write(self, operation) -> bool:
        if not self._database_open():
            return False
        try:
            operation()
        except sqlite3.Error as err:
            if not self._database_open() or "closed database" in str(err).lower():
                self._geo_timer.stop()
                return False
            self.status.setText("Error")
            QMessageBox.critical(
                self,
                "Could not save",
                f"The note was not written to the database.\n\n{err}",
            )
            return False
        return True

    def flush(self) -> None:
        self.editor.stop_idle()
        self._geo_timer.stop()
        if self._deleted:
            return
        self.save_body(show_status=False)
        was_ready = self._ready
        self._ready = True
        self.save_geometry()
        self._ready = was_ready

    def showEvent(self, event) -> None:  # noqa: N802
        super().showEvent(event)
        self._fit_toolbar()
        if not self._ready:
            QTimer.singleShot(0, self._mark_ready)

    def _mark_ready(self) -> None:
        if not isValid(self):
            return
        self._ready = True
        self.save_geometry()

    def moveEvent(self, event) -> None:  # noqa: N802
        super().moveEvent(event)
        if self._placing:
            return
        self._schedule_geometry()

    def resizeEvent(self, event) -> None:  # noqa: N802
        super().resizeEvent(event)
        if self._placing:
            return
        self._schedule_geometry()

    def _schedule_geometry(self) -> None:
        if self._ready and not self._deleted and not self._applying_remote:
            self._geo_timer.start()

    def closeEvent(self, event) -> None:  # noqa: N802
        # Qt cancels QApplication.quit() when a window ignores close.
        # Once a quit is underway, accept so the process can finish.
        if self._deleted or self.controller.quitting:
            self.flush()
            event.accept()
            return
        self.flush()
        self.hide()
        self.controller.note_closed(self)
        if self.controller.quitting:
            event.accept()
        else:
            event.ignore()


def clamp_to_screen(x: int, y: int, width: int, height: int) -> tuple[int, int, int, int]:
    areas: list[tuple[int, int, int, int]] = []
    for screen in QApplication.screens():
        area = screen.availableGeometry()
        areas.append((area.x(), area.y(), area.width(), area.height()))
    return clamp_rect_to_areas(x, y, width, height, areas)


# --- application ------------------------------------------------------------


class BackupSettingsDialog(QDialog):
    def __init__(self, db: Database, parent: QWidget | None) -> None:
        super().__init__(parent)
        self.db = db
        self._path = db.backup_dir()
        self.setWindowTitle("Backup settings")
        self.days = QSpinBox()
        self.days.setRange(1, 7)
        self.days.setValue(db.backup_every_days())
        self.days.setSuffix(" days")
        self.folder = QLabel(str(self._path))
        self.folder.setWordWrap(True)
        choose = QPushButton("Choose folder")
        choose.clicked.connect(self._choose)
        note = QLabel(
            f"Automatic copies are named {AUTO_BACKUP_PREFIX} and the last {BACKUP_KEEP} are kept."
        )
        note.setWordWrap(True)
        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Save | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.accepted.connect(self._save)
        buttons.rejected.connect(self.reject)
        form = QFormLayout(self)
        form.addRow("Automatic backup every", self.days)
        form.addRow("Folder", self.folder)
        form.addRow("", choose)
        form.addRow(note)
        form.addRow(buttons)

    def _choose(self) -> None:
        picked = QFileDialog.getExistingDirectory(self, "Backup folder", str(self._path))
        if picked:
            self._path = Path(picked)
            self.folder.setText(str(self._path))

    def _save(self) -> None:
        try:
            self._path.mkdir(parents=True, exist_ok=True)
            notes = notes_dir_of(self.db.path)
            cfg = read_config()
            if cfg and not cfg.get("_broken") and str(cfg.get("notes_dir", "")).strip():
                notes = Path(str(cfg["notes_dir"])).expanduser()
            write_config(notes, self._path)
            set_config_values({"backup_every_days": str(self.days.value())})
            self.db.meta_set("backup_every_days", str(self.days.value()))
            self.db.meta_set("backup_dir", str(self._path))
            self.db.conn.commit()
        except (sqlite3.Error, OSError) as err:
            QMessageBox.critical(self, "Backup settings", plain_os_error(self._path, err) if isinstance(err, OSError) else str(err))
            return
        self.accept()


def count_notes_in(path: Path) -> int:
    src = path.expanduser().resolve()
    conn = sqlite3.connect(f"{src.as_uri()}?mode=ro", uri=True)
    try:
        row = conn.execute("SELECT count(*) FROM notes").fetchone()
    finally:
        conn.close()
    if row is None:
        raise sqlite3.DatabaseError("That file has no notes table.")
    return int(row[0])


class Controller:
    def __init__(self, db: Database, icon: QIcon):
        self.db = db
        self.icon = icon
        self.windows: dict[int, NoteWindow] = {}
        self.hidden: dict[int, NoteWindow] = {}
        self._kept: list[NoteWindow] = []
        self.quitting = False
        self.tray: QSystemTrayIcon | None = None
        self._moved_lock = None
        self._data_version: int | None = None
        self._poll = QTimer()
        self._poll.setInterval(POLL_MS)

    def open_initial(self) -> None:
        """Open every note. An existing empty file gets one blank note."""
        notes = self.db.all_notes()
        created = False
        if not notes:
            origin_x, origin_y = self.cascade_origin(0)
            notes = [self.db.create_note(body="", x=origin_x, y=origin_y)]
            created = True
        for note in notes:
            if note.dismissed:
                continue
            window = self._create_window(note)
            if created and note.body == "":
                window.enable_name_hint()

    def _create_window(self, note: Note) -> NoteWindow:
        window = NoteWindow(note, self)
        self.windows[note.id] = window
        window.show()
        return window

    def cascade_origin(self, index: int) -> tuple[int, int]:
        screen = QApplication.primaryScreen()
        step = index % 10
        if screen is None:
            return 72 + step * 28, 72 + step * 28
        area = screen.availableGeometry()
        return area.x() + 72 + step * 28, area.y() + 72 + step * 28

    def new_note(self, near: NoteWindow | None = None) -> None:
        if near is not None and near.isVisible():
            x, y = near.x() + 32, near.y() + 32
            screen = QApplication.primaryScreen()
            if screen is not None:
                area = screen.availableGeometry()
                if x + DEFAULT_WIDTH > area.right() or y + DEFAULT_HEIGHT > area.bottom():
                    x, y = self.cascade_origin(len(self.db.all_notes()))
        else:
            x, y = self.cascade_origin(len(self.db.all_notes()))
        try:
            note = self.db.create_note(x=x, y=y)
        except sqlite3.Error as err:
            QMessageBox.critical(near, "Could not save", str(err))
            return
        window = self._create_window(note)
        window.enable_name_hint()
        window.raise_()
        window.activateWindow()
        window.editor.setFocus()

    def show_note(self, note_id: int) -> None:
        try:
            stored = self.db.get(note_id)
            if stored is not None and stored.dismissed:
                self.db.set_dismissed(note_id, False)
        except sqlite3.Error as err:
            QMessageBox.critical(None, "Could not open note", str(err))
            return
        visible = self.windows.get(note_id)
        if visible is not None:
            visible.showNormal()
            visible.raise_()
            visible.activateWindow()
            return
        hidden = self.hidden.pop(note_id, None)
        if hidden is not None:
            hidden.reload_if_clean()
            self.windows[note_id] = hidden
            hidden.showNormal()
            hidden.raise_()
            hidden.activateWindow()
            return
        note = self.db.get(note_id)
        if note is None:
            return
        self._create_window(note)

    def show_all(self) -> None:
        for note in self.db.all_notes():
            self.show_note(note.id)

    def note_closed(self, window: NoteWindow) -> None:
        self.windows.pop(window.note_id, None)
        if window._deleted:
            return
        self.hidden[window.note_id] = window
        if self.quitting:
            return
        if self.db.master_id() == window.note_id:
            self.quit()
            return
        try:
            self.db.set_dismissed(window.note_id, True)
        except sqlite3.Error as err:
            QMessageBox.critical(window, "Could not close note", str(err))
        tray_up = self.tray is not None and self.tray.isVisible()
        if not self.windows and not tray_up:
            self.quit()

    def discard(self, window: NoteWindow) -> None:
        self.windows.pop(window.note_id, None)
        self.hidden.pop(window.note_id, None)
        self._kept.append(window)
        if not self.quitting and not self.windows:
            self.quit()

    def retarget(self, old_id: int, window: NoteWindow) -> None:
        self.windows.pop(old_id, None)
        self.hidden.pop(old_id, None)
        if window.isVisible():
            self.windows[window.note_id] = window
        else:
            self.hidden[window.note_id] = window

    def start_poll(self) -> None:
        try:
            self._data_version = self.db.data_version()
        except sqlite3.Error:
            self._data_version = None
        self._poll.timeout.connect(self.poll_remote)
        self._poll.start()

    def poll_remote(self) -> None:
        if self.quitting:
            return
        try:
            version = self.db.data_version()
            if version == self._data_version:
                return
            notes = self.db.all_notes()
        except sqlite3.Error:
            return
        self._data_version = version
        self._reconcile(notes)

    def _reconcile(self, notes: list[Note]) -> None:
        by_id = {note.id: note for note in notes}
        known = list(self.windows.keys() | self.hidden.keys())
        for note_id in known:
            window = self.windows.get(note_id) or self.hidden.get(note_id)
            if window is None:
                continue
            incoming = by_id.get(note_id)
            if incoming is None:
                if not window.is_dirty():
                    self.drop_remote(window)
                continue
            if window.is_dirty():
                continue
            window.apply_remote(self.db.classify_if_unset(incoming))
        present = set(self.windows) | set(self.hidden)
        for note in notes:
            if note.id not in present:
                self._create_window(self.db.classify_if_unset(note))

    def drop_remote(self, window: NoteWindow) -> None:
        """A bot removed this note. Stay running even if it was the last window."""
        window._deleted = True
        window.editor.stop_idle()
        window._geo_timer.stop()
        self.windows.pop(window.note_id, None)
        self.hidden.pop(window.note_id, None)
        self._kept.append(window)
        window.hide()

    def fill_menu(self, menu: QMenu, origin: NoteWindow | None) -> None:
        menu.clear()
        menu.addAction("New note", lambda: self.new_note(origin))
        menu.addAction("Show all notes", self.show_all)
        if origin is not None:
            menu.addAction(origin.pin_label(), lambda: origin.toggle_pinned())
        menu.addSeparator()
        notes = self.db.all_notes()
        titles = {note.id: plain_title(note.body) for note in notes}
        extras = same_name_labels(notes)
        master = self.db.master_id()
        if notes:
            listing = QListWidget()
            listing.setObjectName("noteList")
            listing.setFrameShape(QFrame.Shape.NoFrame)
            listing.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
            listing.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
            listing.setTextElideMode(Qt.TextElideMode.ElideRight)
            listing.setFocusPolicy(Qt.FocusPolicy.NoFocus)
            for note in notes:
                title = titles[note.id]
                extra = extras.get(note.id)
                if extra and extra.startswith("(#"):
                    title = f"{title}  {extra}"
                elif extra:
                    title = f"{title}, {extra}"
                if note.id == master:
                    title = f"{title}  · closes all"
                window = self.windows.get(note.id)
                if window is not None and window.isVisible():
                    title = f"●  {title}"
                elif window is not None or note.id in self.hidden:
                    title = f"○  {title}"
                item = QListWidgetItem(title)
                item.setData(Qt.ItemDataRole.UserRole, note.id)
                listing.addItem(item)
            row_h = listing.sizeHintForRow(0)
            if row_h <= 0:
                row_h = listing.fontMetrics().height() + 8
            listing._gsn_row_h = row_h  # noqa: SLF001 - read back when fitting the menu
            visible = min(NOTE_LIST_ROWS, listing.count())
            listing.setFixedHeight(visible * row_h + 2)
            listing.itemClicked.connect(lambda item, host=menu: self._open_listed_note(item, host))
            action = QWidgetAction(menu)
            action.setDefaultWidget(listing)
            menu.addAction(action)
        menu.addSeparator()
        menu.addAction("Backup database…", lambda: self.backup_database(origin))
        menu.addAction("Restore database…", lambda: self.restore_database(origin))
        menu.addAction("Backup settings…", lambda: self.backup_settings(origin))
        menu.addAction("Settings file…", lambda: self.open_settings_file(origin))
        menu.addAction("Where notes are stored…", lambda: self.show_database_help(origin))
        menu.addSeparator()
        method = autostart_method(os.environ.get("XDG_CURRENT_DESKTOP", ""))
        if method == "xdg":
            login = menu.addAction("Start at login")
            login.setCheckable(True)
            login.setChecked(login_start_enabled(Path.home(), method))
            login.triggered.connect(lambda checked=False: self.set_login_start(bool(checked)))
            menu.addSeparator()
        menu.addAction("Help", lambda: self.show_help(origin))
        menu.addAction("Report a bug or idea", lambda: self.report_feedback(origin))
        menu.addAction("Support gStone", lambda: self.open_support(origin))
        menu.addAction("About gStone", lambda: self.show_about(origin))
        menu.addAction("Quit", self.quit)

    def _open_listed_note(self, item: QListWidgetItem, menu: QMenu) -> None:
        menu.close()
        note_id = item.data(Qt.ItemDataRole.UserRole)
        if isinstance(note_id, int):
            self.show_note(note_id)

    def on_screen_added(self, _screen=None) -> None:
        for window in list(self.windows.values()) + list(self.hidden.values()):
            window.restore_home_if_visible()

    def set_login_start(self, enabled: bool) -> None:
        method = autostart_method(os.environ.get("XDG_CURRENT_DESKTOP", ""))
        if method != "xdg":
            remove_old_login_units(Path.home())
            return
        try:
            set_login_start(
                Path.home(),
                enabled,
                method,
                launcher_desktop_text(),
            )
        except OSError as err:
            QMessageBox.critical(None, APP_TITLE, str(err))

    def setup_tray(self) -> None:
        tray = QSystemTrayIcon(self.icon)
        tray.setToolTip(APP_TITLE)
        menu = FittingMenu()
        menu.aboutToShow.connect(lambda: self.fill_menu(menu, None))
        tray.setContextMenu(menu)
        tray.activated.connect(self._tray_activated)
        self.tray = tray
        if QSystemTrayIcon.isSystemTrayAvailable():
            tray.show()

    def _tray_activated(self, reason: QSystemTrayIcon.ActivationReason) -> None:
        if reason in (
            QSystemTrayIcon.ActivationReason.Trigger,
            QSystemTrayIcon.ActivationReason.DoubleClick,
        ):
            self.show_all()

    def notify(self, text: str, *, warning: bool = False) -> None:
        if self.tray is not None and self.tray.isVisible():
            icon = (
                QSystemTrayIcon.MessageIcon.Warning
                if warning
                else QSystemTrayIcon.MessageIcon.Information
            )
            self.tray.showMessage(APP_TITLE, text, icon, 6000)
            return
        if warning:
            QMessageBox.warning(None, APP_TITLE, text)

    def backup_database(self, parent: QWidget | None) -> None:
        folder = self.db.backup_dir()
        try:
            folder.mkdir(parents=True, exist_ok=True)
        except OSError as err:
            QMessageBox.critical(parent, "Backup failed", plain_os_error(folder, err))
            return
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        suggested = str(folder / f"gstone-notes-{stamp}.gstone")
        path, _selected = QFileDialog.getSaveFileName(
            parent,
            "Backup notes",
            suggested,
            "gStone backup (*.gstone)",
        )
        if not path:
            return
        dest = Path(path)
        try:
            self.db.write_bundle(dest)
        except (sqlite3.Error, OSError) as err:
            QMessageBox.critical(parent, "Backup failed", str(err))
            return
        QMessageBox.information(parent, "Backup saved", backup_saved_text(dest))

    def restore_database(self, parent: QWidget | None) -> None:
        folder = self.db.backup_dir()
        try:
            folder.mkdir(parents=True, exist_ok=True)
        except OSError as err:
            QMessageBox.critical(parent, "Restore failed", plain_os_error(folder, err))
            return
        path, _selected = QFileDialog.getOpenFileName(
            parent,
            "Restore notes",
            str(folder),
            "gStone backup (*.gstone *.db)",
        )
        if not path:
            return
        src = Path(path)
        opened: OpenedBackup | None = None
        try:
            try:
                opened = open_backup(src)
            except sqlite3.DatabaseError as err:
                QMessageBox.critical(parent, "Restore failed", str(err))
                return
            try:
                same_file = src.expanduser().resolve() == self.db.path.resolve()
            except OSError:
                same_file = False
            if same_file or opened.database.resolve() == self.db.path.resolve():
                QMessageBox.warning(
                    parent,
                    "Restore notes",
                    "Choose a backup file, not the live notes.",
                )
                return
            try:
                count = validate_notes_file(opened.database)
            except sqlite3.DatabaseError as err:
                QMessageBox.critical(parent, "Restore failed", str(err))
                return
            box = QMessageBox(parent)
            box.setIcon(QMessageBox.Icon.Warning)
            box.setWindowTitle("Restore notes")
            box.setText(f"Replace the notes on screen with the {count} notes in this file?")
            box.setInformativeText(restore_prompt_text(src))
            box.setStandardButtons(
                QMessageBox.StandardButton.Cancel | QMessageBox.StandardButton.Yes
            )
            box.setDefaultButton(QMessageBox.StandardButton.Cancel)
            if box.exec() != QMessageBox.StandardButton.Yes:
                return
            apply_config = False
            target_notes: Path | None = None
            target_backup: Path | None = None
            if opened.config is not None:
                if config_path().is_file():
                    apply_config = prompt_config_overwrite()
                else:
                    apply_config = True
                if apply_config:
                    try:
                        target_notes, target_backup = parse_config_bytes(opened.config)
                    except sqlite3.DatabaseError as err:
                        QMessageBox.critical(parent, "Restore failed", str(err))
                        return
                    if not target_notes.is_dir():
                        try:
                            target_notes, target_backup = _resolve_missing(
                                target_notes, target_backup, save=False
                            )
                        except StartupStopped:
                            return
            self.flush_all()
            stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
            safety = folder / f"gstone-notes-before-restore-{stamp}.gstone"
            self._poll.stop()
            previous = self.db
            try:
                self.db.write_bundle(safety)
                self.db = commit_restore(
                    self.db, opened, apply_config, target_notes, target_backup
                )
            except (sqlite3.Error, OSError) as err:
                reopened = previous
                if getattr(previous, "closed", False):
                    try:
                        reopened = Database(previous.path)
                    except (sqlite3.Error, OSError) as reopen_err:
                        self._poll.start()
                        QMessageBox.critical(
                            parent,
                            "Restore failed",
                            "The notes were not replaced, and the notes file could not be opened again.\n\n"
                            f"{err}\n\n{reopen_err}\n\nSafety copy:\n{display_path(safety)}",
                        )
                        return
                self.db = reopened
                self._poll.start()
                QMessageBox.critical(
                    parent,
                    "Restore failed",
                    restore_failed_text(reopened.path, err, safety),
                )
                return
            if self.db is not previous:
                self._adopt_moved_database()
            self.replace_windows()
            self._poll.start()
            QMessageBox.information(parent, "Notes restored", restore_done_text(src, safety))
        finally:
            if opened is not None:
                opened.close()

    def _adopt_moved_database(self) -> None:
        global DB_PATH, LOCK_PATH
        DB_PATH = self.db.path
        LOCK_PATH = self.db.path.parent / ".app.lock"
        handle, _pid = acquire_lock(LOCK_PATH)
        self._moved_lock = handle

    def backup_settings(self, parent: QWidget | None) -> None:
        dialog = BackupSettingsDialog(self.db, parent)
        dialog.exec()

    def replace_windows(self) -> None:
        """Drop the open windows and build them again from the database."""
        self.quitting = True
        for window in list(self.windows.values()) + list(self.hidden.values()):
            window._deleted = True
            window.editor.stop_idle()
            window._geo_timer.stop()
            window.hide()
            self._kept.append(window)
        self.windows.clear()
        self.hidden.clear()
        self.quitting = False
        self.open_initial()
        try:
            self._data_version = self.db.data_version()
        except sqlite3.Error:
            self._data_version = None

    def storage_facts(self) -> "StorageFacts":
        cfg = read_config()
        notes_raw = ""
        backup_raw = ""
        if cfg and not cfg.get("_broken"):
            notes_raw = str(cfg.get("notes_dir", "")).strip()
            backup_raw = str(cfg.get("backup_dir", "")).strip()
        if not notes_raw:
            notes_raw = str(notes_dir_of(self.db.path))
        if not backup_raw:
            backup_raw = str(self.db.backup_dir())
        notes = display_configured_path(notes_raw).rstrip("/") + "/database/notes.db"
        backups = display_configured_path(backup_raw)
        settings = display_configured_path(config_path())
        synced = path_is_synced(Path(notes_raw).expanduser())
        return StorageFacts(
            notes=notes,
            backups=backups,
            settings=settings,
            days=self.db.backup_every_days(),
            synced=synced,
        )

    def storage_help_text(self) -> str:
        facts = self.storage_facts()
        extra = ""
        if facts.synced:
            extra = (
                "\n\nThis notes file is inside a synced folder. "
                "Two computers saving it at the same time can damage it. "
                "A folder on this computer, outside the synced drive, is safer. "
                "Backups in a synced folder are fine."
            )
        return (
            "Where your notes are kept\n"
            f"Notes: {facts.notes}\n"
            "This computer only, keep it out of synced folders.\n"
            f"Backups: {facts.backups}\n"
            f"Automatic every {facts.days} days, last {BACKUP_KEEP} kept.\n"
            f"Settings: {facts.settings}\n"
            "Included in backups. All → Settings file. Restart after a change.\n"
            "\n"
            "Saving a note\n"
            "Right-click, then Save as PDF (keeps pictures) or Save as TXT (text only).\n"
            "Drop a TXT or PDF onto a note to attach it."
            f"{extra}"
        )

    def show_database_help(self, parent: QWidget | None) -> None:
        StorageHelpDialog(self.storage_facts(), parent).exec()

    def show_help(self, parent: QWidget | None) -> None:
        HelpDialog(parent).exec()

    def show_about(self, parent: QWidget | None) -> None:
        AboutDialog(parent).exec()

    def report_feedback(self, parent: QWidget | None) -> None:
        open_feedback_mail(parent)

    def open_support(self, _parent: QWidget | None) -> None:
        open_http_url(SUPPORT_URL)

    def open_settings_file(self, parent: QWidget | None) -> None:
        """Open the settings file in the usual editor, or its folder if that fails."""
        path = config_path()
        if not path.is_file():
            notes = notes_dir_of(self.db.path)
            write_config(notes, self.db.backup_dir())
            set_config_values({"backup_every_days": str(self.db.backup_every_days())})
        if _open_path(path) or _open_path(path.parent):
            return
        QMessageBox.warning(
            parent,
            APP_TITLE,
            "The settings file could not be opened.\n\n"
            f"{display_path(path)}",
        )

    def flush_all(self) -> None:
        seen: set[int] = set()
        for window in list(self.windows.values()) + list(self.hidden.values()):
            if window.note_id in seen:
                continue
            seen.add(window.note_id)
            window.flush()

    def quit(self) -> None:
        if self.quitting:
            QCoreApplication.exit(0)
            return
        self.quitting = True
        self.flush_all()
        for window in list(self.windows.values()) + list(self.hidden.values()):
            window.close()
        self.windows.clear()
        self.hidden.clear()
        QCoreApplication.exit(0)



def build_date_text() -> str:
    """The day this AppImage was packed, or nothing when running from source."""
    path = APP_DIR / "build_date.txt"
    try:
        raw = path.read_text(encoding="utf-8").strip().split()[0]
    except (OSError, UnicodeError, IndexError):
        return ""
    parts = raw.split(".")
    if len(parts) != 3:
        return ""
    try:
        stamp = date(int(parts[0]), int(parts[1]), int(parts[2]))
    except ValueError:
        return ""
    return f"{stamp.day} {stamp.strftime('%b %Y')}"


def version_line() -> str:
    """The version, and the build date when this copy was packed."""
    built = build_date_text()
    if not built:
        return f"Version {APP_VERSION}"
    return f"Version {APP_VERSION} · built {built}"


class EasterEgg(QDialog):
    """A small hidden note. Click or Escape closes it. It does not touch the notes."""

    def __init__(self, parent: QWidget | None, when: str) -> None:
        super().__init__(parent)
        self.setWindowTitle(APP_TITLE)
        self.setModal(True)
        words = "Fletch was here"
        if when:
            words = f"{words}\n{when}"
        words = f"{words}\n\nClick to close"
        label = QLabel(words)
        label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        label.setFont(note_font(10))
        layout = QVBoxLayout(self)
        layout.setContentsMargins(18, 16, 18, 16)
        layout.addWidget(label)

    def mousePressEvent(self, event) -> None:  # noqa: N802 - Qt override
        self.accept()

    def keyPressEvent(self, event) -> None:  # noqa: N802 - Qt override
        if event.key() == Qt.Key.Key_Escape:
            self.accept()
            return
        super().keyPressEvent(event)


_egg_requests = 0


def show_easter_egg(parent: QWidget | None) -> None:
    """Ask for the hidden note. A self-test counts the ask and does not open it."""
    global _egg_requests
    _egg_requests += 1
    if _SELF_TEST:
        return
    EasterEgg(parent, build_date_text()).exec()


def _message_icon_label(box: QMessageBox) -> QLabel | None:
    for label in box.findChildren(QLabel):
        if label.text():
            continue
        pixmap = label.pixmap()
        if pixmap is not None and not pixmap.isNull():
            return label
    return None


class _HelpIconClicks(QObject):
    """Five clicks on one icon. A pause of more than two seconds starts again."""

    def __init__(self, box: QWidget, icon: QLabel) -> None:
        super().__init__(box)
        self._box = box
        self._icon = icon
        self._clicks = 0
        self._last = 0.0
        icon.installEventFilter(self)

    def eventFilter(self, watched, event) -> bool:  # noqa: N802 - Qt override
        if watched is not self._icon or not isinstance(event, QMouseEvent):
            return False
        if event.type() not in (QEvent.Type.MouseButtonPress, QEvent.Type.MouseButtonDblClick):
            return False
        if event.button() != Qt.MouseButton.LeftButton:
            return False
        now = time.monotonic()
        if self._last and now - self._last > 2.0:
            self._clicks = 0
        self._last = now
        self._clicks += 1
        if self._clicks >= 5:
            self._clicks = 0
            self._last = 0.0
            show_easter_egg(self._box)
        return False


@dataclass(frozen=True)
class StorageFacts:
    notes: str
    backups: str
    settings: str
    days: int
    synced: bool


class StorageHelpDialog(QDialog):
    """Where the notes are kept. The note icon takes the five hidden clicks."""

    def __init__(self, facts: StorageFacts, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.setObjectName("storageHelp")
        self.setWindowTitle(APP_TITLE)
        self.setModal(True)
        self.setFont(note_font(10))
        self.setWindowIcon(note_icon())
        grey = hint_grey(QColor(DEFAULT_BG)).name()
        self.setStyleSheet(
            f"""
            QDialog#storageHelp {{ background: {DEFAULT_BG}; color: {DEFAULT_FG}; }}
            QLabel {{ color: {DEFAULT_FG}; background: transparent; }}
            QLabel#storageHelpPath {{ color: {grey}; }}
            QPushButton#storageHelpOk {{
                background: transparent;
                color: {DEFAULT_FG};
                border: none;
                border-radius: 4px;
                padding: 6px 18px;
            }}
            QPushButton#storageHelpOk:pressed {{ background: rgba(0, 0, 0, 0.08); }}
            """
        )
        layout = QVBoxLayout(self)
        layout.setContentsMargins(22, 18, 22, 16)
        layout.setSpacing(8)

        heading_font = note_font(12)
        heading_font.setBold(True)
        label_font = note_font(10)
        label_font.setBold(True)

        top = QHBoxLayout()
        top.setSpacing(12)
        icon = QLabel()
        icon.setObjectName("storageHelpIcon")
        icon.setPixmap(note_icon().pixmap(48, 48))
        icon.setFixedSize(48, 48)
        top.addWidget(icon, 0, Qt.AlignmentFlag.AlignTop)
        heading = QLabel("Where your notes are kept")
        heading.setObjectName("storageHelpHeading")
        heading.setFont(heading_font)
        top.addWidget(heading, 1, Qt.AlignmentFlag.AlignVCenter)
        layout.addLayout(top)

        self._add_path(
            layout,
            "Notes",
            facts.notes,
            "This computer only. Keep this folder out of synced folders.",
            label_font,
        )
        self._add_path(
            layout,
            "Backups",
            facts.backups,
            f"Automatic every {facts.days} days. The last {BACKUP_KEEP} are kept.",
            label_font,
        )
        self._add_path(
            layout,
            "Settings",
            facts.settings,
            "Included in backups. Open it from All → Settings file. Restart gStone after a change.",
            label_font,
        )

        layout.addSpacing(6)
        saving = QLabel("Saving a note")
        saving.setObjectName("storageHelpSaving")
        saving.setFont(heading_font)
        layout.addWidget(saving)
        for line in (
            "Right-click, then Save as PDF (keeps pictures) or Save as TXT (text only).",
            "Drop a TXT or PDF onto a note to attach it.",
        ):
            sentence = QLabel(line)
            sentence.setFont(note_font(10))
            sentence.setWordWrap(True)
            layout.addWidget(sentence)
        if facts.synced:
            warning = QLabel(
                "This notes folder is inside a synced folder. "
                "Two computers saving it at the same time can damage it. "
                "A folder on this computer, outside the synced drive, is safer. "
                "Backups in a synced folder are fine."
            )
            warning.setObjectName("storageHelpSynced")
            warning.setFont(note_font(10))
            warning.setWordWrap(True)
            layout.addWidget(warning)

        ok = QPushButton("OK")
        ok.setObjectName("storageHelpOk")
        ok.setFlat(True)
        ok.setIcon(QIcon())
        ok.setFont(note_font(10))
        ok.setDefault(True)
        ok.setAutoDefault(True)
        ok.clicked.connect(self.accept)
        buttons = QHBoxLayout()
        buttons.addStretch(1)
        buttons.addWidget(ok)
        layout.addSpacing(6)
        layout.addLayout(buttons)

        self.setMinimumWidth(440)
        self._help_clicks = _HelpIconClicks(self, icon)

    def _add_path(self, layout: QVBoxLayout, label: str, path: str, caption: str, label_font: QFont) -> None:
        name = QLabel(label)
        name.setFont(label_font)
        layout.addWidget(name)
        shown = QLabel(path)
        shown.setObjectName("storageHelpPath")
        shown.setFont(note_font(10))
        shown.setWordWrap(False)
        shown.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
        layout.addWidget(shown)
        note = QLabel(caption)
        note.setFont(note_font(10))
        note.setWordWrap(True)
        layout.addWidget(note)


class HelpDialog(QDialog):
    """The plain-English Help guide, with the how-it-works picture at the top."""

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.setObjectName("helpGuide")
        self.setWindowTitle("Help")
        self.setModal(True)
        self.setFont(note_font(10))
        self.setWindowIcon(note_icon())
        self.setStyleSheet(
            f"""
            QDialog#helpGuide {{ background: {DEFAULT_BG}; color: {DEFAULT_FG}; }}
            QLabel {{ color: {DEFAULT_FG}; background: transparent; }}
            QTextBrowser#helpGuideText {{
                background: {DEFAULT_BG};
                color: {DEFAULT_FG};
                border: none;
            }}
            QPushButton#helpGuideOk {{
                background: transparent;
                color: {DEFAULT_FG};
                border: none;
                border-radius: 4px;
                padding: 6px 18px;
            }}
            QPushButton#helpGuideOk:pressed {{ background: rgba(0, 0, 0, 0.08); }}
            """
        )
        layout = QVBoxLayout(self)
        layout.setContentsMargins(22, 18, 22, 16)
        layout.setSpacing(8)

        heading_font = note_font(12)
        heading_font.setBold(True)
        top = QHBoxLayout()
        top.setSpacing(12)
        icon = QLabel()
        icon.setObjectName("helpGuideIcon")
        icon.setPixmap(note_icon().pixmap(48, 48))
        icon.setFixedSize(48, 48)
        top.addWidget(icon, 0, Qt.AlignmentFlag.AlignTop)
        heading = QLabel("How to use gStone Sticky Notes")
        heading.setObjectName("helpGuideHeading")
        heading.setFont(heading_font)
        top.addWidget(heading, 1, Qt.AlignmentFlag.AlignVCenter)
        layout.addLayout(top)

        picture = find_how_it_works_png()
        diagram = QLabel()
        diagram.setObjectName("helpGuideDiagram")
        diagram.setAlignment(Qt.AlignmentFlag.AlignCenter)
        if picture is not None:
            loaded = QPixmap(str(picture))
            if not loaded.isNull():
                diagram.setPixmap(
                    loaded.scaledToWidth(640, Qt.TransformationMode.SmoothTransformation)
                )
        layout.addWidget(diagram)

        body = QTextBrowser()
        body.setObjectName("helpGuideText")
        body.setOpenExternalLinks(True)
        body.setFont(note_font(10))
        body.setMarkdown(help_markdown_text())
        body.setMinimumHeight(280)
        layout.addWidget(body, 1)

        ok = QPushButton("OK")
        ok.setObjectName("helpGuideOk")
        ok.setFlat(True)
        ok.setIcon(QIcon())
        ok.setFont(note_font(10))
        ok.setDefault(True)
        ok.setAutoDefault(True)
        ok.clicked.connect(self.accept)
        buttons = QHBoxLayout()
        buttons.addStretch(1)
        buttons.addWidget(ok)
        layout.addSpacing(6)
        layout.addLayout(buttons)

        self.setMinimumWidth(700)
        self.resize(740, 620)


ABOUT_CREDIT = "Designed and tested by Fletch."
ABOUT_COPYRIGHT = "Copyright © 2026 Wayne Fletcher"
ABOUT_LICENCE = "Free and open source under the GNU GPL v3 or later."
ABOUT_USES = "Uses Qt for Python (LGPL) and the Noto Sans font (SIL Open Font Licence)."
ABOUT_TAGLINE = "Sticky notes done better for your Linux desktop."
ABOUT_SITE = "https://github.com/gstone-apps/gstone-sticky-notes"
SUPPORT_URL = "https://ko-fi.com/fletchgstoneapps"
FEEDBACK_ADDRESS = "gstoneapps@protonmail.com"
CLOSED_DATABASE_WARNING = (
    "This note could not be saved because the notes file is closed.\n\n"
    "Your typing is still on screen. Copy it if you need to keep it."
)


def feedback_mailto() -> str:
    """A mailto for a bug or idea. It carries the version, and no note text."""
    subject = f"gStone {APP_VERSION} bug or idea"
    built = build_date_text() or "not packed"
    body = (
        "What happened:\n\n"
        "What I expected:\n\n"
        "Steps:\n\n"
        f"Version: {APP_VERSION}\n"
        f"Built: {built}\n"
    )
    return "mailto:" + FEEDBACK_ADDRESS + "?subject=" + quote(subject) + "&body=" + quote(body)


def _open_mailto(url: str) -> bool:
    """Hand a mailto to the email app. False when nothing opens it."""
    if not url.startswith("mailto:"):
        return False
    try:
        result = subprocess.run(
            ["xdg-open", url],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=5,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    return result.returncode == 0


def open_feedback_mail(parent: QWidget | None) -> None:
    """Open the email app. If that fails, show the address so it can be copied."""
    if _open_mailto(feedback_mailto()):
        return
    FeedbackDialog(parent).exec()


def fit_about_label(label: QLabel) -> None:
    """Let an About label grow with its text. Bold faces need the extra descent."""
    if label.objectName() == "aboutIcon":
        return
    label.setWordWrap(True)
    label.setMaximumHeight(16777215)
    metrics = QFontMetrics(label.font())
    width = label.width() if label.width() >= 40 else 380
    plain = label.text()
    if "<" in plain and ">" in plain:
        plain = re.sub(r"<[^>]+>", "", plain)
    rect = metrics.boundingRect(0, 0, width, 10000, int(Qt.TextFlag.TextWordWrap), plain)
    needed = max(rect.height(), metrics.lineSpacing()) + 4
    label.setMinimumHeight(needed)
    label.adjustSize()


class AboutDialog(QDialog):
    """Version, credits and licence. The note icon takes the five hidden clicks."""

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.setObjectName("aboutGstone")
        self.setWindowTitle("About gStone")
        self.setModal(True)
        self.setFont(note_font(10))
        self.setWindowIcon(note_icon())
        grey = hint_grey(QColor(DEFAULT_BG)).name()
        self.setStyleSheet(
            f"""
            QDialog#aboutGstone {{ background: {DEFAULT_BG}; color: {DEFAULT_FG}; }}
            QLabel {{ color: {DEFAULT_FG}; background: transparent; }}
            QLabel[muted="true"] {{ color: {grey}; }}
            QPushButton#aboutOk {{
                background: transparent;
                color: {DEFAULT_FG};
                border: none;
                border-radius: 4px;
                padding: 6px 18px;
            }}
            QPushButton#aboutOk:pressed {{ background: rgba(0, 0, 0, 0.08); }}
            """
        )
        layout = QVBoxLayout(self)
        layout.setContentsMargins(22, 18, 22, 16)
        layout.setSpacing(8)

        heading_font = note_font(12)
        heading_font.setBold(True)
        credit_font = note_font(10)
        credit_font.setBold(True)

        top = QHBoxLayout()
        top.setSpacing(12)
        icon = QLabel()
        icon.setObjectName("aboutIcon")
        icon.setPixmap(note_icon().pixmap(48, 48))
        icon.setFixedSize(48, 48)
        top.addWidget(icon, 0, Qt.AlignmentFlag.AlignTop)
        titles = QVBoxLayout()
        titles.setSpacing(4)
        title = QLabel(APP_TITLE)
        title.setObjectName("aboutTitle")
        title.setFont(heading_font)
        titles.addWidget(title)
        version = QLabel(version_line())
        version.setObjectName("aboutVersion")
        version.setProperty("muted", True)
        version.setFont(note_font(10))
        titles.addWidget(version)
        top.addLayout(titles, 1)
        layout.addLayout(top)

        tagline = QLabel(ABOUT_TAGLINE)
        tagline.setObjectName("aboutTagline")
        tagline.setFont(note_font(10))
        tagline.setWordWrap(True)
        layout.addWidget(tagline)

        credit = QLabel(ABOUT_CREDIT)
        credit.setObjectName("aboutCredit")
        credit.setFont(credit_font)
        credit.setWordWrap(True)
        layout.addWidget(credit)

        for name, text in (
            ("aboutCopyright", ABOUT_COPYRIGHT),
            ("aboutLicence", ABOUT_LICENCE),
            ("aboutUses", ABOUT_USES),
        ):
            line = QLabel(text)
            line.setObjectName(name)
            line.setProperty("muted", True)
            line.setFont(note_font(10))
            line.setWordWrap(True)
            layout.addWidget(line)

        site = QLabel(f'<a href="{ABOUT_SITE}" style="color: {DEFAULT_FG};">Website</a>')
        site.setObjectName("aboutWebsite")
        site.setFont(note_font(10))
        site.setTextFormat(Qt.TextFormat.RichText)
        site.setTextInteractionFlags(Qt.TextInteractionFlag.TextBrowserInteraction)
        site.setOpenExternalLinks(True)
        layout.addWidget(site)

        grey_link = hint_grey(QColor(DEFAULT_BG)).name()
        bugs = QLabel(
            "Bugs and ideas: "
            f'<a href="{feedback_mailto()}" style="color: {grey_link};">{FEEDBACK_ADDRESS}</a>'
        )
        bugs.setObjectName("aboutFeedback")
        bugs.setProperty("muted", True)
        bugs.setFont(note_font(10))
        bugs.setTextFormat(Qt.TextFormat.RichText)
        bugs.setTextInteractionFlags(Qt.TextInteractionFlag.TextBrowserInteraction)
        bugs.setOpenExternalLinks(True)
        bugs.setWordWrap(True)
        layout.addWidget(bugs)

        support = QLabel(
            f'<a href="{SUPPORT_URL}" style="color: {grey_link};">Support gStone</a>'
        )
        support.setObjectName("aboutSupport")
        support.setProperty("muted", True)
        support.setFont(note_font(10))
        support.setTextFormat(Qt.TextFormat.RichText)
        support.setTextInteractionFlags(Qt.TextInteractionFlag.TextBrowserInteraction)
        support.setOpenExternalLinks(True)
        support.setWordWrap(True)
        layout.addWidget(support)

        ok = QPushButton("OK")
        ok.setObjectName("aboutOk")
        ok.setFlat(True)
        ok.setIcon(QIcon())
        ok.setFont(note_font(10))
        ok.setDefault(True)
        ok.setAutoDefault(True)
        ok.clicked.connect(self.accept)
        buttons = QHBoxLayout()
        buttons.addStretch(1)
        buttons.addWidget(ok)
        layout.addSpacing(6)
        layout.addLayout(buttons)

        self.setMinimumWidth(440)
        self._help_clicks = _HelpIconClicks(self, icon)
        for label in self.findChildren(QLabel):
            if label.property("muted"):
                label.style().unpolish(label)
                label.style().polish(label)
            fit_about_label(label)
        self.adjustSize()


class FeedbackDialog(QDialog):
    """Shown when no email app opens. The address can be copied. Nothing is sent."""

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.setObjectName("feedbackGstone")
        self.setWindowTitle("Report a bug or idea")
        self.setModal(True)
        self.setFont(note_font(10))
        self.setWindowIcon(note_icon())
        self.setStyleSheet(
            f"""
            QDialog#feedbackGstone {{ background: {DEFAULT_BG}; color: {DEFAULT_FG}; }}
            QLabel {{ color: {DEFAULT_FG}; background: transparent; }}
            QPushButton#feedbackOk {{
                background: transparent;
                color: {DEFAULT_FG};
                border: none;
                border-radius: 4px;
                padding: 6px 18px;
            }}
            QPushButton#feedbackOk:pressed {{ background: rgba(0, 0, 0, 0.08); }}
            """
        )
        layout = QVBoxLayout(self)
        layout.setContentsMargins(22, 18, 22, 16)
        layout.setSpacing(8)
        words = QLabel("No email app opened. Copy this address and send from there.")
        words.setFont(note_font(10))
        words.setWordWrap(True)
        layout.addWidget(words)
        address = QLabel(FEEDBACK_ADDRESS)
        address.setObjectName("feedbackAddress")
        address.setFont(note_font(10))
        address.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
        layout.addWidget(address)
        ok = QPushButton("OK")
        ok.setObjectName("feedbackOk")
        ok.setFlat(True)
        ok.setIcon(QIcon())
        ok.setFont(note_font(10))
        ok.setDefault(True)
        ok.setAutoDefault(True)
        ok.clicked.connect(self.accept)
        buttons = QHBoxLayout()
        buttons.addStretch(1)
        buttons.addWidget(ok)
        layout.addSpacing(6)
        layout.addLayout(buttons)
        self.setMinimumWidth(420)


def open_http_url(url: str) -> bool:
    """Open an http or https address in the browser. Nothing is sent by the app."""
    if not isinstance(url, str) or not (url.startswith("https://") or url.startswith("http://")):
        return False
    try:
        result = subprocess.run(
            ["xdg-open", url],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=5,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    return result.returncode == 0


def _open_path(path: Path) -> bool:
    """Hand a file or folder to the system. False when that cannot be done."""
    try:
        result = subprocess.run(
            ["xdg-open", str(path)],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=5,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    return result.returncode == 0


def acquire_lock(path: Path) -> tuple[object | None, str]:
    path.parent.mkdir(parents=True, exist_ok=True)
    handle = open(path, "a+", encoding="utf-8")
    try:
        fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        handle.seek(0)
        pid = handle.read().strip() or "unknown"
        handle.close()
        return None, pid
    handle.seek(0)
    handle.truncate()
    handle.write(str(os.getpid()))
    handle.flush()
    return handle, ""


def release_attachment_clipboard() -> None:
    """Drop a copied file chip before exit.

    The clipboard owner is this process. Letting Qt destroy that value after
    Python has finished was crashing the app on quit.
    """
    app = QApplication.instance()
    if app is None:
        return
    clipboard = app.clipboard()
    mime = clipboard.mimeData()
    if mime is None or not mime.hasFormat(CLIP_MIME):
        return
    clipboard.clear()


def install_shutdown_signals(app: QApplication, quit_fn) -> None:
    """Save and quit when the session sends SIGTERM, or the user presses Ctrl+C."""
    read_fd, write_fd = os.pipe()
    os.set_blocking(read_fd, False)
    os.set_blocking(write_fd, False)
    signal.set_wakeup_fd(write_fd)

    def _handler(_signum, _frame):
        return None

    signal.signal(signal.SIGTERM, _handler)
    signal.signal(signal.SIGINT, _handler)
    notifier = QSocketNotifier(read_fd, QSocketNotifier.Type.Read, app)
    state = {"done": False}

    def _on_ready(*_args) -> None:
        if state["done"]:
            return
        state["done"] = True
        try:
            while True:
                chunk = os.read(read_fd, 256)
                if not chunk:
                    break
        except (BlockingIOError, OSError):
            pass
        notifier.setEnabled(False)
        quit_fn()

    notifier.activated.connect(_on_ready)
    app._gsn_shutdown = (notifier, read_fd, write_fd, state)  # noqa: SLF001 - keep the pipe alive


def open_notes_database(path: Path) -> Database:
    """Open the notes file. A file that was not there yet gets the welcome note."""
    fresh = not path.is_file()
    db = Database(path)
    if fresh:
        db.add_welcome_note()
    return db


def run_app() -> int:
    global DB_PATH, LOCK_PATH
    prefer_x11_platform()
    desktop_id = prepare_desktop_portal()
    app = QApplication(sys.argv)
    app.aboutToQuit.connect(release_attachment_clipboard)
    app.aboutToQuit.connect(cleanup_opened_temps)
    app.setApplicationName(APP_NAME)
    app.setApplicationDisplayName(APP_TITLE)
    app.setDesktopFileName(desktop_id)
    app.setWindowIcon(note_icon())
    app.setQuitOnLastWindowClosed(False)
    # Catch SIGTERM before the notes file exists. The shutdown test sends
    # the signal as soon as that file appears, and creating it used to
    # happen before the handler was installed.
    shutdown_quit = {"fn": lambda: QCoreApplication.exit(0)}
    install_shutdown_signals(app, lambda: shutdown_quit["fn"]())

    try:
        migrate_legacy_names()
        remove_old_login_units(Path.home())
        notes_dir, backup_dir = resolve_startup()
        ensure_config_defaults()
    except StartupStopped:
        return 0
    except OSError as err:
        QMessageBox.critical(None, APP_TITLE, str(err))
        return 1

    DB_PATH = notes_db_path(notes_dir)
    LOCK_PATH = notes_lock_path(notes_dir)
    lock, other_pid = acquire_lock(LOCK_PATH)
    if lock is None:
        QMessageBox.information(
            None,
            APP_TITLE,
            f"{APP_TITLE} is already running "
            f"(process {other_pid}).\n\n"
            "Use the tray icon or the notes already on the desktop. "
            "They may be on another workspace.",
        )
        return 0

    try:
        db = open_notes_database(DB_PATH)
        db.meta_set("backup_dir", str(backup_dir))
        sync_backup_interval(db)
        db.conn.commit()
    except sqlite3.Error as err:
        lock.close()
        QMessageBox.critical(
            None,
            APP_TITLE,
            f"Could not open the notes:\n{display_path(DB_PATH)}\n\n{err}",
        )
        return 1

    controller = Controller(db, app.windowIcon())
    shutdown_quit["fn"] = controller.quit
    app.screenAdded.connect(controller.on_screen_added)
    app.aboutToQuit.connect(controller.flush_all)
    controller.setup_tray()
    controller.open_initial()
    controller.start_poll()
    try:
        saved = db.maybe_auto_backup()
    except (sqlite3.Error, OSError) as err:
        controller.notify(f"Automatic backup did not run.\n\n{err}", warning=True)
    else:
        if saved is not None:
            controller.notify(f"Automatic backup saved:\n{saved}")
    code = app.exec()
    try:
        db.close()
    finally:
        lock.close()
    return code


# --- self-test --------------------------------------------------------------


def _doc_with(markup: str) -> QTextDocument:
    document = QTextDocument()
    document.setDefaultFont(NOTE_FONT)
    load_markup(document, markup)
    return document


def _canonical(markup: str) -> str:
    return dump_markup(_doc_with(markup))


def _check_welcome(app: QApplication) -> None:
    """A new database gets one welcome note. An existing empty one gets a blank note."""
    shown = document_plain(_doc_with(WELCOME_BODY))
    if "Welcome to gStone" not in shown or "Type - then Space to start a bullet" not in shown:
        raise SystemExit(f"welcome text {shown!r}")
    if "Type \\-" in shown:
        raise SystemExit(f"welcome text still has a backslash {shown!r}")
    if "Try it: Ctrl+B this is bold Ctrl+B and now back to normal" not in shown:
        raise SystemExit(f"welcome bold example {shown!r}")
    if shown != document_plain(_doc_with(_canonical(WELCOME_BODY))):
        raise SystemExit("welcome markup did not round-trip")
    fresh_path = notes_db_path(default_notes_dir())
    if fresh_path.exists():
        raise SystemExit(f"welcome test found an existing database {fresh_path}")
    first = open_notes_database(fresh_path)
    notes = first.all_notes()
    if len(notes) != 1:
        raise SystemExit(f"fresh home notes {len(notes)}")
    note = notes[0]
    if plain_title(note.body) != "Welcome to gStone":
        raise SystemExit(f"welcome title {plain_title(note.body)!r}")
    if not note.body.startswith("**Welcome to gStone**"):
        raise SystemExit("welcome body")
    if first.meta_get("welcome_shown") != "1":
        raise SystemExit("welcome_shown was not recorded")
    if note.bg_color != DEFAULT_BG or note.text_color != DEFAULT_FG:
        raise SystemExit(f"welcome colours {note.bg_color} {note.text_color}")
    if note.font_size != DEFAULT_FONT_SIZE:
        raise SystemExit(f"welcome font {note.font_size}")
    origin_x = note.x if note.x is not None else 0
    origin_y = note.y if note.y is not None else 0
    fitted = clamp_rect_to_areas(
        origin_x, origin_y, note.width, note.height, [(0, 0, 1920, 1080)]
    )
    if (fitted[2], fitted[3]) != (note.width, note.height):
        raise SystemExit(
            f"welcome does not fit 1920x1080 {note.width}x{note.height} -> {fitted}"
        )
    document = _doc_with(note.body)
    title_runs = _iter_runs(document.begin())
    if title_runs != [(False, True, False, "Welcome to gStone")]:
        raise SystemExit(f"welcome title runs {title_runs!r}")
    saw_italic = False
    saw_bullet = False
    saw_underline = False
    block = document.begin()
    while block.isValid():
        if block.textList() is not None:
            saw_bullet = True
        for italic, _bold, underline, text in _iter_runs(block):
            if italic and "Sticky notes done better" in text:
                saw_italic = True
            if underline and text == "underline":
                saw_underline = True
        block = block.next()
    if not saw_italic or not saw_bullet or not saw_underline:
        raise SystemExit(
            f"welcome formatting italic={saw_italic} bullet={saw_bullet} underline={saw_underline}"
        )
    saw_bold_example = False
    block = document.begin()
    while block.isValid():
        runs = _iter_runs(block)
        plain = "".join(text for _italic, _bold, _underline, text in runs)
        if "this is bold" in plain:
            bold_bits = [text for _italic, bold, _underline, text in runs if bold]
            plain_bits = "".join(
                text for _italic, bold, _underline, text in runs if not bold
            )
            if bold_bits == ["this is bold"] and plain_bits.count("Ctrl+B") == 2:
                saw_bold_example = True
        block = block.next()
    if not saw_bold_example:
        raise SystemExit("welcome bold example formatting")
    controller = Controller(first, note_icon())
    controller.open_initial()
    if len(first.all_notes()) != 1 or list(controller.windows) != [note.id]:
        raise SystemExit(
            f"fresh home open_initial {[item.id for item in first.all_notes()]}"
        )
    window = controller.windows[note.id]
    if window.editor._name_hint:
        raise SystemExit("welcome note showed the name hint")
    app.processEvents()
    scroll = window.editor.verticalScrollBar()
    if scroll.maximum() > 0:
        raise SystemExit(
            f"welcome scrolls {scroll.maximum()} at {window.width()}x{window.height()}"
        )
    window._deleted = True
    window.editor.stop_idle()
    window._geo_timer.stop()
    window.hide()
    welcome_id = note.id
    first.close()

    second = open_notes_database(fresh_path)
    again = second.all_notes()
    if len(again) != 1 or again[0].id != welcome_id:
        raise SystemExit(f"second start notes {[item.id for item in again]}")
    if second.meta_get("welcome_shown") != "1":
        raise SystemExit("welcome_shown lost")
    second_controller = Controller(second, note_icon())
    second_controller.open_initial()
    if len(second.all_notes()) != 1 or list(second_controller.windows) != [welcome_id]:
        raise SystemExit(
            f"second start added a note {[item.id for item in second.all_notes()]}"
        )
    for again_window in list(second_controller.windows.values()):
        again_window._deleted = True
        again_window.editor.stop_idle()
        again_window._geo_timer.stop()
        again_window.hide()
    second.close()

    empty_path = fresh_path.parent / "empty.db"
    made = Database(empty_path)
    if made.all_notes():
        raise SystemExit("new database was not empty")
    made.close()
    reopened = open_notes_database(empty_path)
    if reopened.all_notes():
        raise SystemExit("empty database gained a welcome note")
    if reopened.meta_get("welcome_shown") == "1":
        raise SystemExit("empty database recorded welcome_shown")
    empty_controller = Controller(reopened, note_icon())
    empty_controller.open_initial()
    blank_notes = reopened.all_notes()
    if len(blank_notes) != 1 or blank_notes[0].body != "":
        raise SystemExit(f"empty database notes {[note.body for note in blank_notes]!r}")
    if reopened.meta_get("welcome_shown") == "1":
        raise SystemExit("blank note recorded welcome_shown")
    blank_window = empty_controller.windows.get(blank_notes[0].id)
    if blank_window is None or not blank_window.editor._name_hint:
        raise SystemExit("blank note name hint was off")
    blank_id = blank_notes[0].id
    for blank_window in list(empty_controller.windows.values()):
        blank_window._deleted = True
        blank_window.editor.stop_idle()
        blank_window._geo_timer.stop()
        blank_window.hide()
    reopened.close()

    again_empty = open_notes_database(empty_path)
    again_controller = Controller(again_empty, note_icon())
    again_controller.open_initial()
    again_blank = again_empty.all_notes()
    if len(again_blank) != 1 or again_blank[0].id != blank_id or again_blank[0].body != "":
        raise SystemExit(
            f"second start on empty database {[note.id for note in again_blank]}"
        )
    if again_empty.meta_get("welcome_shown") == "1":
        raise SystemExit("second start recorded welcome_shown")
    for again_window in list(again_controller.windows.values()):
        again_window._deleted = True
        again_window.editor.stop_idle()
        again_window._geo_timer.stop()
        again_window.hide()
    again_empty.close()


def _refuse_self_test_popup(*args, **_kwargs):
    parts = [str(arg) for arg in args if isinstance(arg, str)]
    raise SystemExit("popup during self-test: " + " | ".join(parts))


def _refuse_self_test_exec(self, *_args, **_kwargs):
    raise SystemExit(f"popup during self-test: {self.windowTitle()} | {self.text()}")


def run_self_test() -> int:
    global IMAGE_MAX_BYTES, _SELF_TEST
    _SELF_TEST = True
    isolate = Path(tempfile.mkdtemp(prefix="gstone-selftest-"))
    os.environ["HOME"] = str(isolate)
    os.environ["XDG_CONFIG_HOME"] = str(isolate / ".config")
    os.environ["XDG_DATA_HOME"] = str(isolate / ".local" / "share")
    os.environ.setdefault("QT_QPA_PLATFORM", "offscreen")
    QMessageBox.critical = _refuse_self_test_popup
    QMessageBox.warning = _refuse_self_test_popup
    QMessageBox.information = _refuse_self_test_popup
    QMessageBox.question = _refuse_self_test_popup
    QMessageBox.exec = _refuse_self_test_exec
    app = QApplication.instance() or QApplication(sys.argv)

    expectations = {
        "": "",
        "Hello": "Hello",
        "Hello *world*!": "Hello *world*!",
        "**bold**": "**bold**",
        "***both***": "***both***",
        "__under__": "__under__",
        "**__both__**": "**__both__**",
        "*__lean__*": "*__lean__*",
        "say \\__": "say \\__",
        "say **now** and *then*": "say **now** and *then*",
        "*all italic*": "*all italic*",
        "a *b* c *d* e": "a *b* c *d* e",
        "line\nline2": "line\nline2",
        "- one\n- two": "   - one\n   - two",
        "- one\n\t- nested": "   - one\n\t   - nested",
        "\tindented": "\tindented",
        "\\- not a bullet": "\\- not a bullet",
        "cost is \\*5\\*": "cost is \\*5\\*",
        "  - spaced indent": "   - spaced indent",
        "*odd": "\\*odd",
        "plain\n- bullet *item*\n\tmore": "plain\n   - bullet *item*\n\tmore",
        " hello": " hello",
        "a\\\\b": "a\\\\b",
        "hello\\": "hello\\\\",
    }

    for source, expected in expectations.items():
        if expected is None:
            continue
        got = _canonical(source)
        if got != expected:
            raise SystemExit(f"markup mismatch for {source!r}: got {got!r}")
        if _canonical(got) != got:
            raise SystemExit(f"markup did not settle for {source!r}: {_canonical(got)!r}")

    document = _doc_with("Hello *world*!")
    runs = _iter_runs(document.begin())
    if runs != [(False, False, False, "Hello "), (True, False, False, "world"), (False, False, False, "!")]:
        raise SystemExit(f"italic runs wrong: {runs!r}")
    document = _doc_with("**bold** and *lean*")
    runs = _iter_runs(document.begin())
    if runs != [(False, True, False, "bold"), (False, False, False, " and "), (True, False, False, "lean")]:
        raise SystemExit(f"bold runs wrong: {runs!r}")
    document = _doc_with("__under__ and **__both__**")
    runs = _iter_runs(document.begin())
    if runs != [(False, False, True, "under"), (False, False, False, " and "), (False, True, True, "both")]:
        raise SystemExit(f"underline runs wrong: {runs!r}")
    linked = _doc_with("see https://example.com now")
    if "__" in dump_markup(linked):
        raise SystemExit(f"a web address was stored as underline {dump_markup(linked)!r}")
    under_doc = _doc_with("__under__")
    under_fmt = None
    block = under_doc.begin()
    iterator = block.begin()
    while not iterator.atEnd():
        fragment = iterator.fragment()
        if "under" in fragment.text():
            under_fmt = fragment.charFormat()
        iterator += 1
    if under_fmt is None or not under_fmt.fontUnderline():
        raise SystemExit("underline did not load")
    under_pdf = isolate / "under.pdf"
    write_note_pdf(under_doc, under_pdf)
    if not under_pdf.read_bytes().startswith(b"%PDF"):
        raise SystemExit("underlined pdf export")
    if export_stem("Buy milk\nmore") != "Buy milk":
        raise SystemExit("export name")
    if export_stem("- *milk*") != "milk":
        raise SystemExit("export name markup")
    if export_stem("**Meet**") != "Meet":
        raise SystemExit("export name bold")
    if export_stem("a/b:c*?.txt") != "abc.txt":
        raise SystemExit(f"export name cleaned {export_stem('a/b:c*?.txt')!r}")
    if export_stem("\n   ") != "note":
        raise SystemExit("export name fallback")
    if export_stem("Hello.") != "Hello":
        raise SystemExit("export name trim")
    if export_stem("[attachment: wayne.pdf]") != "wayne.pdf":
        raise SystemExit(f"export name attachment {export_stem('[attachment: wayne.pdf]')!r}")
    named = QTextDocument()
    load_markup(named, "he{{gsn:abcd1234}}lo", names={"abcd1234": "wayne.pdf"})
    if document_plain(named) != "he[attachment: wayne.pdf]lo":
        raise SystemExit(f"chip text {document_plain(named)!r}")
    if dump_markup(named) != "he{{gsn:abcd1234}}lo":
        raise SystemExit(f"chip markup {dump_markup(named)!r}")
    if dump_markup(_doc_with("see {{gsn:abcd1234}}")) != "see {{gsn:abcd1234}}":
        raise SystemExit("unknown attachment mark was swallowed")

    document = _doc_with("- one\n\t- two")
    first, second = document.begin(), document.begin().next()
    if first.textList() is None or _logical_level(first) != 0:
        raise SystemExit("first bullet indent")
    if second.textList() is None or _logical_level(second) != 1:
        raise SystemExit("nested bullet indent")
    if first.blockFormat().leftMargin() <= 0:
        raise SystemExit("default bullet has no gap")
    if second.blockFormat().leftMargin() <= first.blockFormat().leftMargin():
        raise SystemExit("nested bullet is not further in")

    document = _doc_with("hello")
    indent_block(document.begin(), 1)
    if dump_markup(document) != "\thello":
        raise SystemExit(f"indent failed: {dump_markup(document)!r}")
    toggle_bullet_block(document.begin())
    if dump_markup(document) != "\t   - hello":
        raise SystemExit(f"bullet indent failed: {dump_markup(document)!r}")
    indent_block(document.begin(), 1)
    if dump_markup(document) != "\t\t   - hello":
        raise SystemExit(f"deeper bullet failed: {dump_markup(document)!r}")
    indent_block(document.begin(), -1)
    indent_block(document.begin(), -1)
    toggle_bullet_block(document.begin())
    if dump_markup(document) != "hello":
        raise SystemExit(f"outdent failed: {dump_markup(document)!r}")

    if normalize_color("ffe566", DEFAULT_BG) != "#FFE566":
        raise SystemExit("color normalize")
    if normalize_color("#abc", DEFAULT_BG) != "#AABBCC":
        raise SystemExit("short color")
    if normalize_color("nope", DEFAULT_BG) != DEFAULT_BG:
        raise SystemExit("bad color")
    if plain_title("- *milk*") != "milk":
        raise SystemExit("title")
    if plain_title("Picnic {{gsnp:abcd1234}} basket") != "Picnic basket":
        raise SystemExit(f"picture token stayed in the title {plain_title('Picnic {{gsnp:abcd1234}} basket')!r}")
    if plain_title("{{gsnp:abcd1234}}") != "[picture]":
        raise SystemExit("picture-only title")
    if plain_title("{{gsnp:abcd1234}}\nShopping") != "Shopping":
        raise SystemExit("picture line hid the title")
    if "{{gsnp:" in plain_title("Note {{gsnp:abcd1234}} end"):
        raise SystemExit("picture token leaked")
    home_backup = Path.home() / "Documents" / "GStone Backups" / "gstone-notes-1.gstone"
    saved_text = backup_saved_text(home_backup)
    if "/home/" in saved_text or str(Path.home()) in saved_text:
        raise SystemExit(f"backup message names the home folder {saved_text!r}")
    if "Saved a backup here:\n~/Documents/GStone Backups/gstone-notes-1.gstone\n" not in saved_text:
        raise SystemExit(f"backup message {saved_text!r}")
    safety_backup = Path.home() / "Documents" / "GStone Backups" / "gstone-notes-before-restore-1.gstone"
    restored_text = restore_done_text(home_backup, safety_backup)
    prompt_text = restore_prompt_text(home_backup)
    failed_text = restore_failed_text(Path.home() / ".local/share/gstone/database/notes.db", OSError("disk"), safety_backup)
    for label, text in (("restore", restored_text), ("prompt", prompt_text), ("failed", failed_text)):
        if "/home/" in text or str(Path.home()) in text:
            raise SystemExit(f"{label} message names the home folder {text!r}")
    if not restored_text.startswith("Restored notes from:\n~/Documents/GStone Backups/gstone-notes-1.gstone"):
        raise SystemExit(f"restore message {restored_text!r}")
    if "Safety copy:\n~/Documents/GStone Backups/gstone-notes-before-restore-1.gstone" not in restored_text:
        raise SystemExit(f"restore safety path {restored_text!r}")
    outside_text = backup_saved_text(Path("/tmp/gstone-outside.gstone"))
    if "/home/" in outside_text or outside_text.splitlines()[1] != "/tmp/gstone-outside.gstone":
        raise SystemExit(f"outside backup path {outside_text!r}")

    spans = url_spans("See https://example.com.")
    if spans != [(4, 23, "https://example.com")]:
        raise SystemExit(f"url span {spans!r}")
    if _canonical("See https://example.com.") != "See https://example.com.":
        raise SystemExit("url markup changed")
    if url_spans("https://example.com.") != [(0, 19, "https://example.com")]:
        raise SystemExit("trailing stop stayed inside the link")

    areas = [(0, 0, 1920, 1080), (1920, 0, 1920, 1080)]
    if clamp_rect_to_areas(1800, 60, 490, 340, areas) != (1800, 60, 490, 340):
        raise SystemExit("edge note moved")
    if clamp_rect_to_areas(-800, 60, 490, 340, areas) != (0, 60, 490, 340):
        raise SystemExit("off-screen note was not slid on")
    wide = clamp_rect_to_areas(5000, 60, 3000, 340, areas)
    if wide != (1920, 60, 1920, 340):
        raise SystemExit(f"wide clamp {wide}")

    editor = NoteEditor()
    if editor.placeholderText():
        raise SystemExit("placeholder still set")
    editor.setPlainText("-")
    cursor = editor.textCursor()
    cursor.movePosition(QTextCursor.MoveOperation.End)
    editor.setTextCursor(cursor)
    if not editor._try_dash_bullet():
        raise SystemExit("dash bullet was not taken")
    if editor.document().begin().textList() is None:
        raise SystemExit("dash bullet did not create a list")
    if dump_markup(editor.document()) != "   - ":
        raise SystemExit(f"dash bullet dump {dump_markup(editor.document())!r}")

    mime = QMimeData()
    mime.setHtml('<p><span style="color:#ff0000;font-size:28pt"><i>hello</i></span></p>')
    mime.setText("hello")
    paste_editor = NoteEditor()
    paste_editor.insertFromMimeData(mime)
    pasted = dump_markup(paste_editor.document())
    if pasted not in {"*hello*", "hello"}:
        raise SystemExit(f"paste markup {pasted!r}")
    fragment = paste_editor.document().begin().begin().fragment()
    if fragment.isValid() and fragment.charFormat().foreground().style() != Qt.BrushStyle.NoBrush:
        raise SystemExit("paste kept a text color")

    with tempfile.TemporaryDirectory() as tmp:
        database = Database(Path(tmp) / "notes.db")
        mode = database.conn.execute("PRAGMA journal_mode").fetchone()[0]
        if str(mode).lower() != "delete":
            raise SystemExit(f"journal mode {mode}")
        note = database.create_note(body="*hi*", bg_color="ff0", text_color="#000", x=10, y=20)
        if note.bg_color != "#FFFF00":
            raise SystemExit(f"stored color {note.bg_color}")
        if note.font_size != DEFAULT_FONT_SIZE:
            raise SystemExit(f"default font size {note.font_size}")
        database.update_font_size(note.id, 99)
        grown = database.get(note.id)
        if grown is None or grown.font_size != MAX_FONT_SIZE:
            raise SystemExit(f"font size clamp {None if grown is None else grown.font_size}")
        database.update_body(note.id, "Buy milk")
        reloaded = database.get(note.id)
        if reloaded is None or reloaded.body != "Buy milk":
            raise SystemExit("reload body")
        backup = database.backup()
        check = sqlite3.connect(backup)
        found = check.execute("SELECT body FROM notes WHERE id = ?", (note.id,)).fetchone()
        check.close()
        if found is None or found[0] != "Buy milk":
            raise SystemExit("backup mismatch")
        database.update_body(note.id, "changed")
        database.restore_from(backup)
        restored = database.get(note.id)
        if restored is None or restored.body != "Buy milk":
            raise SystemExit(f"restore failed {None if restored is None else restored.body!r}")
        plain = database.create_note(body="plain color")
        if plain.bg_color != DEFAULT_BG or plain.text_color != DEFAULT_FG:
            raise SystemExit(f"default colors {plain.bg_color} {plain.text_color}")
        chosen = database.create_note(body="kept yellow", bg_color=LEGACY_BG, text_color=LEGACY_FG)
        if chosen.bg_color != LEGACY_BG or chosen.text_color != LEGACY_FG:
            raise SystemExit("chosen yellow was rewritten")
        folder = Path(tmp) / "auto"
        database.meta_set("backup_dir", str(folder))
        database.meta_set("backup_every_days", "7")
        database.conn.commit()
        first = database.maybe_auto_backup(date(2026, 11, 2))
        if first is None or not first.is_file() or not str(first).startswith(str(folder)):
            raise SystemExit(f"auto backup missing {first}")
        if database.maybe_auto_backup(date(2026, 11, 3)) is not None:
            raise SystemExit("auto backup ran inside the interval")
        later = database.maybe_auto_backup(date(2026, 11, 9))
        if later is None or not later.is_file():
            raise SystemExit("auto backup was not due after 7 days")
        pile = [folder / f"{AUTO_BACKUP_PREFIX}{index}.db" for index in range(8)]
        for index, path in enumerate(pile):
            path.write_bytes(b"x")
            os.utime(path, (index + 1000, index + 1000))
        dropped = backups_to_drop(pile, BACKUP_KEEP)
        if len(dropped) != 1 or dropped[0] != pile[0]:
            raise SystemExit(f"prune {dropped}")
        if backup_is_due(None, 7, date(2026, 11, 2)) is not True:
            raise SystemExit("missing backup date")
        if backup_is_due("2026-11-02", 7, date(2026, 11, 8)):
            raise SystemExit("6 days should wait")
        if not backup_is_due("2026-10-26", 7, date(2026, 11, 2)):
            raise SystemExit("7 days should be due")
        if clamp_backup_days(0) != 1 or clamp_backup_days(99) != 7 or clamp_backup_days("nope") != 7:
            raise SystemExit("backup days")
        database.delete_note(note.id)
        if database.get(note.id) is not None:
            raise SystemExit("delete failed")
        if database.update_body(note.id, "still here"):
            raise SystemExit("update on a deleted note")

        cfg_file = config_path()
        cfg_before = cfg_file.read_bytes() if cfg_file.is_file() else None
        set_config_values({"word_tags": "true"})
        request = database.create_note(body="Alex: check the ThinkPad updates")
        if request.for_bot != "Alex" or request.status != "open" or request.source != APP_SOURCE:
            raise SystemExit(f"request classify {request}")
        database.conn.execute(
            "UPDATE notes SET status = 'done' WHERE id = ?",
            (request.id,),
        )
        database.conn.commit()
        if not database.update_body(request.id, "Alex: check the ThinkPad updates\nmore"):
            raise SystemExit("update request failed")
        kept = database.get(request.id)
        if kept is None or kept.status != "done" or kept.for_bot != "Alex":
            raise SystemExit(f"status not kept {kept}")
        if not database.update_body(request.id, "Grox: check the ThinkPad updates"):
            raise SystemExit("bot change update failed")
        moved = database.get(request.id)
        if moved is None or moved.for_bot != "Grox" or moved.status != "open":
            raise SystemExit(f"bot change {moved}")
        if not database.update_body(request.id, "plain note"):
            raise SystemExit("clear update failed")
        cleared = database.get(request.id)
        if cleared is None or cleared.for_bot is not None or cleared.status is not None:
            raise SystemExit(f"request not cleared {cleared}")
        unset = database.create_note(body="Alex: from a bot insert")
        database.conn.execute(
            "UPDATE notes SET for_bot = NULL, status = NULL WHERE id = ?",
            (unset.id,),
        )
        database.conn.commit()
        classified = database.classify_if_unset(database.get(unset.id))
        if classified.for_bot != "Alex" or classified.status != "open":
            raise SystemExit(f"classify unset {classified}")
        if cfg_before is None:
            cfg_file.unlink(missing_ok=True)
        else:
            cfg_file.write_bytes(cfg_before)

        lock_path = Path(tmp) / "app.lock"
        held, _held_pid = acquire_lock(lock_path)
        again, other_pid = acquire_lock(lock_path)
        if held is None or again is not None:
            raise SystemExit(f"lock failed {other_pid!r}")
        held.close()
        database.close()

        legacy = Path(tmp) / "legacy.db"
        raw = sqlite3.connect(legacy)
        raw.execute(
            """
            CREATE TABLE notes (
                id INTEGER PRIMARY KEY,
                body TEXT NOT NULL DEFAULT '',
                bg_color TEXT NOT NULL DEFAULT '#FFE566',
                text_color TEXT NOT NULL DEFAULT '#000000',
                x INTEGER,
                y INTEGER,
                width INTEGER NOT NULL DEFAULT 420,
                height INTEGER NOT NULL DEFAULT 340,
                pinned INTEGER NOT NULL DEFAULT 0,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            )
            """
        )
        raw.execute(
            "INSERT INTO notes (body, created_at, updated_at) VALUES ('old', 't', 't')"
        )
        raw.commit()
        raw.close()
        upgraded = Database(legacy)
        migrated = upgraded.get(1)
        if migrated is None or migrated.font_size != DEFAULT_FONT_SIZE or migrated.body != "old":
            raise SystemExit(f"migration failed: {migrated}")
        if migrated.source != APP_SOURCE or migrated.for_bot is not None or migrated.status is not None:
            raise SystemExit(f"migration columns {migrated}")
        if migrated.dismissed:
            raise SystemExit("legacy note started dismissed")
        if migrated.bg_color != DEFAULT_BG or migrated.text_color != DEFAULT_FG:
            raise SystemExit(f"legacy color {migrated.bg_color} {migrated.text_color}")
        upgraded.close()

        if not QSvgRenderer(str(ICON_SVG)).isValid():
            raise SystemExit("icon svg did not load")

        gold_path = Path(tmp) / "gold.db"
        raw_gold = sqlite3.connect(gold_path)
        raw_gold.execute(
            """
            CREATE TABLE notes (
                id INTEGER PRIMARY KEY,
                body TEXT NOT NULL DEFAULT '',
                bg_color TEXT NOT NULL,
                text_color TEXT NOT NULL,
                x INTEGER,
                y INTEGER,
                width INTEGER NOT NULL DEFAULT 420,
                height INTEGER NOT NULL DEFAULT 340,
                pinned INTEGER NOT NULL DEFAULT 0,
                created_at TEXT NOT NULL,
                updated_at TEXT NOT NULL
            )
            """
        )
        raw_gold.executemany(
            "INSERT INTO notes (body, bg_color, text_color, created_at, updated_at) VALUES (?, ?, ?, 't', 't')",
            (
                ("gold", PREVIOUS_DEFAULT_BG, DEFAULT_FG),
                ("gold other text", PREVIOUS_DEFAULT_BG, "#FFFFFF"),
                ("picked", "#112233", DEFAULT_FG),
                ("already", DEFAULT_BG, "#1B1C0C"),
            ),
        )
        raw_gold.commit()
        raw_gold.close()
        gold_db = Database(gold_path)
        gold_rows = {note.body: note for note in gold_db.all_notes()}
        if gold_rows["gold"].bg_color != DEFAULT_BG or gold_rows["gold"].text_color != DEFAULT_FG:
            raise SystemExit(f"gold recolor {gold_rows['gold'].bg_color} {gold_rows['gold'].text_color}")
        if gold_rows["gold other text"].bg_color != PREVIOUS_DEFAULT_BG:
            raise SystemExit("hand-picked text on gold was recolored")
        if gold_rows["picked"].bg_color != "#112233":
            raise SystemExit("hand-picked background was recolored")
        if gold_rows["already"].bg_color != DEFAULT_BG or gold_rows["already"].text_color != "#1B1C0C":
            raise SystemExit("pale note with its own text was changed")
        gold_db.conn.execute(
            "UPDATE notes SET bg_color = ? WHERE body = 'gold'",
            (PREVIOUS_DEFAULT_BG,),
        )
        gold_db.conn.commit()
        gold_db.close()
        gold_again = Database(gold_path)
        second = {note.body: note for note in gold_again.all_notes()}
        if second["gold"].bg_color != PREVIOUS_DEFAULT_BG:
            raise SystemExit("gold recolor ran twice")
        fresh = gold_again.create_note(body="new note")
        if fresh.bg_color != DEFAULT_BG or fresh.text_color != DEFAULT_FG:
            raise SystemExit(f"new note color {fresh.bg_color} {fresh.text_color}")
        gold_again.close()
        pin_db = Database(Path(tmp) / "pin.db")
        pin_controller = Controller(pin_db, note_icon())
        pin_note = pin_db.create_note(body="pin me", x=80, y=80)
        window = pin_controller._create_window(pin_note)
        app.processEvents()
        if not window.isVisible():
            raise SystemExit("note did not show")
        if window.pin_label() != "Keep on top" or window.pin_button.toolTip() != "Keep on top":
            raise SystemExit(f"pin label {window.pin_label()!r} {window.pin_button.toolTip()!r}")
        if window.pin_button.icon().isNull():
            raise SystemExit("pin icon missing")
        window._ready = True
        window.move(180, 140)
        window.resize(430, 360)
        app.processEvents()
        window.save_geometry()
        placed = pin_db.get(pin_note.id)
        got = None if placed is None else (placed.x, placed.y, placed.width, placed.height)
        expected = (window.x(), window.y(), window.width(), window.height())
        if got != expected:
            raise SystemExit(f"geometry not stored {got} vs {expected}")
        window.apply_pin(True, persist=True)
        app.processEvents()
        if not window.isVisible():
            raise SystemExit("pin hid the note")
        if not bool(window.windowFlags() & Qt.WindowType.WindowStaysOnTopHint):
            raise SystemExit("pin flag missing")
        if window.pin_label() != "Stop keeping on top":
            raise SystemExit(f"pinned label {window.pin_label()!r}")
        if window.pin_button.icon().isNull():
            raise SystemExit("pinned note has no pin icon")
        window.apply_pin(False, persist=True)
        app.processEvents()
        if not window.isVisible():
            raise SystemExit("unpin hid the note")
        if bool(window.windowFlags() & Qt.WindowType.WindowStaysOnTopHint):
            raise SystemExit("unpin left the flag")
        stored = pin_db.get(pin_note.id)
        if stored is None or stored.pinned:
            raise SystemExit(f"unpin was not saved {stored}")
        minus = [button for button in window.tools if button.toolTip() == "Delete note"]
        if len(minus) != 1 or minus[0].text() != "−":
            raise SystemExit("delete button is not a minus")
        bolds = [button for button in window.tools if button.text() == "B"]
        if len(bolds) != 1 or "Ctrl+B" not in bolds[0].toolTip():
            raise SystemExit("bold button missing")
        window.resize(490, 340)
        app.processEvents()
        needed = window.bar.sizeHint().width()
        if needed > 490:
            raise SystemExit(f"toolbar wider than 490: {needed}")
        window.set_body("hello")
        cursor = window.editor.textCursor()
        cursor.select(QTextCursor.SelectionType.Document)
        window.editor.setTextCursor(cursor)
        window.toggle_bold()
        if dump_markup(window.editor.document()) != "**hello**":
            raise SystemExit(f"bold toggle {dump_markup(window.editor.document())!r}")
        window.toggle_bold()
        if dump_markup(window.editor.document()) != "hello":
            raise SystemExit("bold did not toggle off")
        cursor = window.editor.textCursor()
        cursor.select(QTextCursor.SelectionType.Document)
        window.editor.setTextCursor(cursor)
        from PySide6.QtTest import QTest

        window.editor.setFocus()
        QTest.keyClick(window.editor, Qt.Key.Key_B, Qt.KeyboardModifier.ControlModifier)
        app.processEvents()
        if dump_markup(window.editor.document()) != "**hello**":
            raise SystemExit(f"ctrl+b {dump_markup(window.editor.document())!r}")
        if hasattr(window, "files"):
            raise SystemExit("attachment bar is still on the note")
        sample = Path(tmp) / "wayne.pdf"
        sample.write_bytes(b"%PDF-1.4 demo")
        window.set_body("hello")
        cursor = window.editor.textCursor()
        cursor.setPosition(2)
        window.editor.setTextCursor(cursor)
        window.insert_attachment_paths([sample])
        if document_plain(window.editor.document()) != "he[attachment: wayne.pdf]llo":
            raise SystemExit(f"chip position {document_plain(window.editor.document())!r}")
        markup = dump_markup(window.editor.document())
        found = MARK_RE.search(markup)
        if found is None or markup != f"he{attachment_mark(found.group(1))}llo":
            raise SystemExit(f"chip markup {markup!r}")
        file_id = found.group(1)
        if window._file_bytes(file_id) != ("wayne.pdf", b"%PDF-1.4 demo"):
            raise SystemExit("chip bytes missing")
        stored_chip = pin_db.get(pin_note.id)
        if (
            stored_chip is None
            or attachment_mark(file_id) not in stored_chip.body
            or b"%PDF-1.4 demo" not in (stored_chip.attachments or b"")
        ):
            raise SystemExit("chip was not stored")
        cursor = window.editor.textCursor()
        cursor.select(QTextCursor.SelectionType.Document)
        window.editor.setTextCursor(cursor)
        window.toggle_bold()
        bold_markup = dump_markup(window.editor.document())
        if attachment_mark(file_id) not in bold_markup or "**he**" not in bold_markup:
            raise SystemExit(f"bold ate the chip {bold_markup!r}")
        chip_txt = Path(tmp) / "chip.txt"
        write_note_txt(document_plain(window.editor.document()), chip_txt)
        if "[attachment: wayne.pdf]" not in chip_txt.read_text(encoding="utf-8"):
            raise SystemExit("txt export hid the attachment")
        chip_pdf = Path(tmp) / "chip.pdf"
        write_note_pdf(window.editor.document(), chip_pdf)
        if not chip_pdf.read_bytes().startswith(b"%PDF"):
            raise SystemExit("pdf export with a chip")
        window.editor.setFocus()
        cursor = window.editor.textCursor()
        cursor.select(QTextCursor.SelectionType.Document)
        window.editor.setTextCursor(cursor)
        QTest.keyClick(window.editor, Qt.Key.Key_X, Qt.KeyboardModifier.ControlModifier)
        app.processEvents()
        if attachment_mark(file_id) in dump_markup(window.editor.document()):
            raise SystemExit("cut left the chip")
        QTest.keyClick(window.editor, Qt.Key.Key_V, Qt.KeyboardModifier.ControlModifier)
        app.processEvents()
        pasted = dump_markup(window.editor.document())
        if attachment_mark(file_id) not in pasted:
            raise SystemExit(f"paste lost the chip {pasted!r}")
        window.save_body(False)
        pasted_row = pin_db.get(window.note_id)
        if pasted_row is None or b"%PDF-1.4 demo" not in (pasted_row.attachments or b""):
            raise SystemExit("paste lost the file bytes")
        removed = False
        block = window.editor.document().begin()
        while block.isValid() and not removed:
            iterator = block.begin()
            while not iterator.atEnd():
                fragment = iterator.fragment()
                if chip_identity(fragment.charFormat()) is not None:
                    killer = window.editor.textCursor()
                    killer.setPosition(fragment.position())
                    killer.setPosition(
                        fragment.position() + fragment.length(),
                        QTextCursor.MoveMode.KeepAnchor,
                    )
                    killer.removeSelectedText()
                    removed = True
                    break
                iterator += 1
            block = block.next()
        if not removed:
            raise SystemExit("could not find the chip to delete")
        window.save_body(False)
        cleared = pin_db.get(window.note_id)
        if cleared is None or "gsn:" in cleared.body or cleared.attachments:
            raise SystemExit(f"delete left the file {None if cleared is None else cleared.body!r}")
        if "he" not in cleared.body or "lo" not in cleared.body:
            raise SystemExit(f"delete lost the text {cleared.body!r}")
        window.set_body("hello")
        drop_mime = QMimeData()
        drop_mime.setUrls([QUrl.fromLocalFile(str(sample))])
        from PySide6.QtCore import QPointF

        window.editor.dropEvent(
            QDropEvent(
                QPointF(8, 8),
                Qt.DropAction.CopyAction,
                drop_mime,
                Qt.MouseButton.LeftButton,
                Qt.KeyboardModifier.NoModifier,
            )
        )
        dropped = document_plain(window.editor.document())
        if "[attachment: wayne.pdf]" not in dropped or "hello" not in dropped:
            raise SystemExit(f"drop missed the note {dropped!r}")

        window.hide()
        pin_db.close()

        close_db = Database(Path(tmp) / "close.db")
        master = close_db.create_note(body="1", x=100, y=120)
        other = close_db.create_note(body="", x=220, y=160)
        if close_db.master_id() != master.id:
            raise SystemExit(f"master id {close_db.master_id()} expected {master.id}")
        close_controller = Controller(close_db, note_icon())
        master_window = close_controller._create_window(master)
        other_window = close_controller._create_window(other)
        app.processEvents()
        close_controller.note_closed(other_window)
        if close_controller.quitting:
            raise SystemExit("closing a later note quit the app")
        kept = close_db.get(other.id)
        if kept is None or not kept.dismissed:
            raise SystemExit(f"later note was not kept {kept}")
        if close_db.get(master.id) is None or close_db.get(master.id).dismissed:
            raise SystemExit("master note was dismissed")
        if master.id not in close_controller.windows:
            raise SystemExit("master window was closed")
        close_db.close()
        reopened = Database(Path(tmp) / "close.db")
        visible = [note.id for note in reopened.all_notes() if not note.dismissed]
        if visible != [master.id]:
            raise SystemExit(f"dismissed note would open again {visible}")
        starter = Controller(reopened, note_icon())
        starter.open_initial()
        if list(starter.windows) != [master.id]:
            raise SystemExit(f"startup windows {list(starter.windows)}")
        for starter_window in starter.windows.values():
            starter_window.hide()
        reopened.set_dismissed(other.id, False)
        if reopened.get(other.id) is None or reopened.get(other.id).dismissed:
            raise SystemExit("could not bring the note back")
        reopened.close()
        master_window.hide()

    saved_platform = os.environ.get("QT_QPA_PLATFORM")
    os.environ.pop("QT_QPA_PLATFORM", None)
    prefer_x11_platform()
    if os.environ.get("QT_QPA_PLATFORM") != "xcb;wayland":
        raise SystemExit("xcb was not selected")
    os.environ["QT_QPA_PLATFORM"] = "offscreen"
    prefer_x11_platform()
    if os.environ.get("QT_QPA_PLATFORM") != "offscreen":
        raise SystemExit("self-test platform was replaced")
    if saved_platform is None:
        os.environ.pop("QT_QPA_PLATFORM", None)
    else:
        os.environ["QT_QPA_PLATFORM"] = saved_platform

    wide = QImage(2000, 40, QImage.Format.Format_RGB32)
    wide.fill(QColor("#336699"))
    png, reason = png_from_qimage(wide)
    if png is None or reason:
        raise SystemExit(f"picture shrink failed {reason}")
    loaded = QImage()
    if not loaded.loadFromData(png, "PNG"):
        raise SystemExit("shrunk picture is not png")
    if max(loaded.width(), loaded.height()) > IMAGE_MAX_EDGE:
        raise SystemExit(f"picture still large {loaded.width()}x{loaded.height()}")
    if len(png) > IMAGE_MAX_BYTES:
        raise SystemExit("shrunk picture is over the size limit")
    packed = pack_images([png, png])
    if unpack_images(packed) != [png, png]:
        raise SystemExit("picture pack failed")
    if picture_refusal(IMAGE_MAX_COUNT, 10) == "":
        raise SystemExit("fifth picture was allowed")
    saved_limit = IMAGE_MAX_BYTES
    IMAGE_MAX_BYTES = 10
    try:
        refused, why = png_from_qimage(wide)
    finally:
        IMAGE_MAX_BYTES = saved_limit
    if refused is not None or "1 MB" not in why:
        raise SystemExit(f"oversized picture was accepted {why!r}")

    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        desktop_text = "[Desktop Entry]\nExec=python3 sticky_notes.py\n"
        if autostart_method("KDE") != "xdg" or autostart_method("ubuntu:GNOME") != "xdg":
            raise SystemExit("autostart method wrong")
        if autostart_method("i3") != "" or autostart_method("sway:wlroots") != "":
            raise SystemExit("other desktop offered a login method")
        desktop = home / ".config" / "autostart" / "sticky-notes.desktop"
        service = home / ".config" / "systemd" / "user" / "gstone.service"
        old_service = home / ".config" / "systemd" / "user" / "graystone-sticky-notes.service"
        service.parent.mkdir(parents=True, exist_ok=True)
        service.write_text("ExecStart=/usr/bin/python3 sticky_notes.py\n", encoding="utf-8")
        old_service.write_text("ExecStart=/usr/bin/python3 graystone\n", encoding="utf-8")
        set_login_start(home, True, "xdg", desktop_text)
        if not desktop.is_file() or desktop.read_text(encoding="utf-8") != desktop_text:
            raise SystemExit("xdg login file wrong")
        if service.exists() or old_service.exists():
            raise SystemExit("old login unit was left behind")
        if not login_start_enabled(home, "xdg"):
            raise SystemExit("xdg login not seen")
        foreign = service
        foreign.write_text("ExecStart=/usr/bin/other-daemon\n", encoding="utf-8")
        set_login_start(home, False, "xdg", desktop_text)
        if desktop.exists():
            raise SystemExit("login file left behind")
        if not foreign.is_file():
            raise SystemExit("a unit that is not ours was removed")
        saved_appimage = os.environ.get("APPIMAGE")
        os.environ["APPIMAGE"] = "/tmp/gStone-1.35.1-x86_64.AppImage"
        try:
            launched = launcher_desktop_text()
        finally:
            if saved_appimage is None:
                os.environ.pop("APPIMAGE", None)
            else:
                os.environ["APPIMAGE"] = saved_appimage
        if 'Exec="/tmp/gStone-1.35.1-x86_64.AppImage"' not in launched or "/usr/bin/python3" in launched:
            raise SystemExit(f"appimage autostart {launched!r}")

        pic_db = Database(home / "pics.db")
        pictured = pic_db.create_note(body="plain")
        IMAGE_MAX_BYTES = 10
        try:
            refused, _why = png_from_qimage(wide)
        finally:
            IMAGE_MAX_BYTES = saved_limit
        unchanged = pic_db.get(pictured.id)
        if refused is not None or unchanged is None or unchanged.body != "plain" or unchanged.images is not None:
            raise SystemExit("refused picture changed the note")
        if not pic_db.update_images(pictured.id, packed):
            raise SystemExit("picture was not stored")
        pic_db.update_body(pictured.id, "still plain")
        kept = pic_db.get(pictured.id)
        if kept is None or kept.body != "still plain" or kept.images != packed:
            raise SystemExit("text save wiped pictures")
        backup = pic_db.write_backup(home / "pics-backup.db")
        pic_db.close()
        restored = Database(backup)
        again = restored.get(pictured.id)
        if (
            again is None
            or unpack_images(again.images) != [png, png]
            or "still plain" not in again.body
            or "gsnp:" not in again.body
        ):
            raise SystemExit("backup dropped pictures")
        restored.close()

        paste_db = Database(home / "paste.db")
        paste_controller = Controller(paste_db, note_icon())
        paste_note = paste_db.create_note(body="keep")
        paste_window = paste_controller._create_window(paste_note)
        mime = QMimeData()
        mime.setText("typed")
        paste_window.editor.insertFromMimeData(mime)
        if "typed" not in paste_window.editor.toPlainText():
            raise SystemExit("text paste did not stay plain")
        paste_window.editor.set_guard(True)
        paste_window.hide()
        paste_db.close()

        shot = QImage(36, 18, QImage.Format.Format_RGB32)
        shot.fill(QColor("#2255AA"))
        encoded = QBuffer()
        encoded.open(QBuffer.OpenModeFlag.WriteOnly)
        if not shot.save(encoded, "PNG"):
            raise SystemExit("test picture was not encoded")
        png = bytes(encoded.data())
        shot_db = Database(home / "shot.db")
        shot_controller = Controller(shot_db, note_icon())
        shot_note = shot_db.create_note(body="keep")
        shot_window = shot_controller._create_window(shot_note)
        png_mime = QMimeData()
        png_mime.setData("image/png", QByteArray(png))
        png_mime.setText("file:///tmp/ignored.png")
        if not shot_window.editor.canInsertFromMimeData(png_mime):
            raise SystemExit("image/png paste was refused")
        end = shot_window.editor.textCursor()
        end.movePosition(QTextCursor.MoveOperation.End)
        shot_window.editor.setTextCursor(end)
        shot_window.editor.insertFromMimeData(png_mime)
        shot_plain = document_plain(shot_window.editor.document())
        if "keep" not in shot_plain or "[picture]" not in shot_plain or "ignored.png" in shot_plain:
            raise SystemExit(f"screenshot paste changed the text {shot_plain!r}")
        stored = shot_db.get(shot_note.id)
        pasted_pics = unpack_images(stored.images if stored else None)
        if (
            stored is None
            or len(pasted_pics) != 1
            or len(picture_ids_in_document(shot_window.editor.document())) != 1
            or "gsnp:" not in (stored.body or "")
        ):
            raise SystemExit("screenshot paste was not stored")
        pix_note = shot_db.create_note(body="pix")
        pix_window = shot_controller._create_window(pix_note)
        pix_mime = QMimeData()
        pix_mime.setImageData(QPixmap.fromImage(shot))
        pix_window.editor.insertFromMimeData(pix_mime)
        pix_row = shot_db.get(pix_note.id)
        pix_plain = document_plain(pix_window.editor.document())
        if pix_row is None or "pix" not in pix_plain or "[picture]" not in pix_plain or len(unpack_images(pix_row.images)) != 1:
            raise SystemExit("pixmap paste was not stored")
        key_note = shot_db.create_note(body="key")
        key_window = shot_controller._create_window(key_note)
        key_mime = QMimeData()
        key_mime.setData("image/png", QByteArray(png))
        app.clipboard().setMimeData(key_mime)
        # paste() is the command Ctrl+V runs, including the check that used to refuse image/png.
        key_window.editor.paste()
        key_row = shot_db.get(key_note.id)
        key_plain = document_plain(key_window.editor.document())
        if (
            key_row is None
            or "key" not in key_plain
            or "[picture]" not in key_plain
            or len(unpack_images(key_row.images)) != 1
        ):
            raise SystemExit("ctrl+v of image/png did not store the picture")
        app.clipboard().setText("keyed")
        key_window.editor.paste()
        if "keyed" not in key_window.editor.toPlainText():
            raise SystemExit("text ctrl+v stopped working")
        sample_png = home / "shot.png"
        sample_png.write_bytes(png)
        drop_note = shot_db.create_note(body="hello")
        drop_window = shot_controller._create_window(drop_note)
        drop_mime = QMimeData()
        drop_mime.setUrls([QUrl.fromLocalFile(str(sample_png))])
        from PySide6.QtCore import QPointF

        drop_window.editor.dropEvent(
            QDropEvent(
                QPointF(8, 8),
                Qt.DropAction.CopyAction,
                drop_mime,
                Qt.MouseButton.LeftButton,
                Qt.KeyboardModifier.NoModifier,
            )
        )
        drop_plain = document_plain(drop_window.editor.document())
        if "hello" not in drop_plain or "[picture]" not in drop_plain or "shot.png" in drop_plain:
            raise SystemExit(f"image drop changed the text {drop_plain!r}")
        drop_row = shot_db.get(drop_note.id)
        if (
            drop_row is None
            or len(unpack_images(drop_row.images)) != 1
            or len(picture_ids_in_document(drop_window.editor.document())) != 1
        ):
            raise SystemExit("image drop was not stored")
        copy_note = shot_db.create_note(body="hello")
        copy_window = shot_controller._create_window(copy_note)
        copy_mime = QMimeData()
        copy_mime.setUrls([QUrl.fromLocalFile(str(sample_png))])
        copy_window.editor.insertFromMimeData(copy_mime)
        copy_row = shot_db.get(copy_note.id)
        copy_plain = document_plain(copy_window.editor.document())
        if (
            copy_row is None
            or "hello" not in copy_plain
            or "[picture]" not in copy_plain
            or len(unpack_images(copy_row.images)) != 1
        ):
            raise SystemExit("pasted image file was not stored")
        jpg_path = home / "shot.jpg"
        jpg_buffer = QBuffer()
        jpg_buffer.open(QBuffer.OpenModeFlag.WriteOnly)
        if not shot.save(jpg_buffer, "JPG"):
            raise SystemExit("test jpeg was not encoded")
        jpg_path.write_bytes(bytes(jpg_buffer.data()))
        jpg_note = shot_db.create_note(body="hello")
        jpg_window = shot_controller._create_window(jpg_note)
        jpg_mime = QMimeData()
        jpg_mime.setUrls([QUrl.fromLocalFile(str(jpg_path))])
        jpg_window.editor.insertFromMimeData(jpg_mime)
        jpg_row = shot_db.get(jpg_note.id)
        jpg_plain = document_plain(jpg_window.editor.document())
        if jpg_row is None or "hello" not in jpg_plain or "[picture]" not in jpg_plain or len(unpack_images(jpg_row.images)) != 1:
            raise SystemExit("jpeg file paste was not stored")
        shot_window.hide()
        reopened = shot_controller._create_window(shot_db.get(shot_note.id))
        if len(picture_ids_in_document(reopened.editor.document())) != 1 or "keep" not in document_plain(reopened.editor.document()):
            raise SystemExit("reopen hid the pasted picture")
        shot_backup = shot_db.write_backup(home / "shot-backup.db")
        for extra in (shot_window, pix_window, key_window, drop_window, copy_window, jpg_window, reopened):
            extra.editor.set_guard(True)
            extra.hide()
        shot_db.close()
        shot_restored = Database(shot_backup)
        backed = shot_restored.get(shot_note.id)
        if (
            backed is None
            or unpack_images(backed.images) != pasted_pics
            or "keep" not in backed.body
            or "gsnp:" not in backed.body
        ):
            raise SystemExit("backup dropped the pasted picture")
        shot_restored.close()

        def line_box(editor, position):
            document = editor.document()
            block = document.findBlock(position)
            text_layout = block.layout()
            if text_layout is None:
                raise SystemExit("missing line layout")
            line = text_layout.lineForTextPosition(max(0, position - block.position()))
            if not line.isValid():
                raise SystemExit(f"missing line at {position}")
            rect = line.rect()
            top = document.documentLayout().blockBoundingRect(block).top()
            return rect.translated(0, top)

        def overlaps(one, two) -> bool:
            return one.top() < two.bottom() - 1 and two.top() < one.bottom() - 1

        wide_shot = QImage(900, 420, QImage.Format.Format_RGB32)
        wide_shot.fill(QColor("#336699"))
        for widget in app.topLevelWidgets():
            if isinstance(widget, NoteWindow):
                widget.editor.set_guard(True)
                widget.hide()
        flow_db = Database(home / "flow.db")
        flow_controller = Controller(flow_db, note_icon())
        flow_note = flow_db.create_note(body="AAA\nBBB")
        flow_window = flow_controller._create_window(flow_note)
        flow_window.resize(480, 360)
        flow_window.show()
        app.processEvents()
        flow_cursor = flow_window.editor.textCursor()
        flow_cursor.movePosition(QTextCursor.MoveOperation.Start)
        flow_cursor.movePosition(QTextCursor.MoveOperation.Down)
        flow_window.editor.setTextCursor(flow_cursor)
        flow_window.add_clipboard_image(wide_shot)
        flow_doc = flow_window.editor.document()
        flow_plain = document_plain(flow_doc)
        if flow_plain != "AAA\n[picture]BBB" and flow_plain != "AAA\n[picture]\nBBB":
            raise SystemExit(f"picture was not inserted between the lines {flow_plain!r}")
        pic_pos = None
        text_spots: list[tuple[str, int]] = []
        block = flow_doc.begin()
        while block.isValid():
            iterator = block.begin()
            while not iterator.atEnd():
                fragment = iterator.fragment()
                if picture_identity(fragment.charFormat()) is not None:
                    pic_pos = fragment.position()
                elif fragment.text().strip():
                    text_spots.append((fragment.text(), fragment.position()))
                iterator += 1
            block = block.next()
        if pic_pos is None or [label for label, _pos in text_spots] != ["AAA", "BBB"]:
            raise SystemExit(f"picture flow lost a line {text_spots}")
        above = line_box(flow_window.editor, text_spots[0][1])
        picture_box = line_box(flow_window.editor, pic_pos)
        below = line_box(flow_window.editor, text_spots[1][1])
        if picture_box.height() < 80:
            raise SystemExit(f"picture reserved no height {picture_box.height()}")
        if overlaps(above, picture_box) or overlaps(picture_box, below) or not (above.bottom() <= picture_box.top() + 1 and picture_box.bottom() <= below.top() + 1):
            raise SystemExit(
                f"picture covered text above {above.top()},{above.bottom()} picture {picture_box.top()},{picture_box.bottom()} below {below.top()},{below.bottom()}"
            )
        between = flow_window.editor.textCursor()
        between.setPosition(text_spots[1][1])
        flow_window.editor.setTextCursor(between)
        QTest.keyClick(flow_window.editor, Qt.Key.Key_Return)
        QTest.keyClicks(flow_window.editor, "MID")
        app.processEvents()
        mid_plain = document_plain(flow_window.editor.document())
        if "AAA" not in mid_plain or "MID" not in mid_plain or "BBB" not in mid_plain or mid_plain.count("[picture]") != 1:
            raise SystemExit(f"could not type after the picture {mid_plain!r}")
        flow_window.add_clipboard_image(wide_shot)
        two_plain = document_plain(flow_window.editor.document())
        if two_plain.count("[picture]") != 2 or "MID" not in two_plain:
            raise SystemExit(f"second picture was not inserted {two_plain!r}")
        picture_positions: list[int] = []
        mid_pos = None
        block = flow_window.editor.document().begin()
        while block.isValid():
            iterator = block.begin()
            while not iterator.atEnd():
                fragment = iterator.fragment()
                if picture_identity(fragment.charFormat()) is not None:
                    picture_positions.append(fragment.position())
                elif "MID" in fragment.text():
                    mid_pos = fragment.position()
                iterator += 1
            block = block.next()
        if len(picture_positions) != 2 or mid_pos is None:
            raise SystemExit("two pictures and the text between them were not found")
        first_box = line_box(flow_window.editor, picture_positions[0])
        mid_box = line_box(flow_window.editor, mid_pos)
        second_box = line_box(flow_window.editor, picture_positions[1])
        if overlaps(first_box, mid_box) or overlaps(mid_box, second_box) or not (
            first_box.bottom() <= mid_box.top() + 1 and mid_box.bottom() <= second_box.top() + 1
        ):
            raise SystemExit(
                f"text between pictures was covered {first_box.bottom()} {mid_box.top()},{mid_box.bottom()} {second_box.top()}"
            )
        before_enter = flow_window.editor.textCursor()
        before_enter.setPosition(picture_positions[0])
        flow_window.editor.setTextCursor(before_enter)
        QTest.keyClick(flow_window.editor, Qt.Key.Key_Return)
        app.processEvents()
        if document_plain(flow_window.editor.document()).count("[picture]") != 2:
            raise SystemExit("enter before a picture removed it")
        flow_window.save_body(False)
        flow_saved = flow_db.get(flow_note.id)
        if flow_saved is None or len(unpack_images(flow_saved.images)) != 2 or flow_saved.body.count("gsnp:") != 2:
            raise SystemExit("save lost a picture in the text")
        flow_window.hide()
        flow_again = flow_controller._create_window(flow_db.get(flow_note.id))
        flow_again.resize(480, 220)
        flow_again.show()
        app.processEvents()
        if document_plain(flow_again.editor.document()) != document_plain(flow_window.editor.document()):
            raise SystemExit("reopen changed the picture text")
        scroll = flow_again.editor.verticalScrollBar()
        if scroll.maximum() <= 0:
            raise SystemExit("pictures did not extend the note enough to scroll")
        first_reopened = picture_ids_in_document(flow_again.editor.document())[0]
        first_at = None
        block = flow_again.editor.document().begin()
        while block.isValid() and first_at is None:
            iterator = block.begin()
            while not iterator.atEnd():
                fragment = iterator.fragment()
                if picture_identity(fragment.charFormat()) == first_reopened:
                    first_at = fragment.position()
                    break
                iterator += 1
            block = block.next()
        if first_at is None:
            raise SystemExit("reopen lost the first picture")
        caret = QTextCursor(flow_again.editor.document())
        caret.setPosition(first_at)
        flow_again.editor.setTextCursor(caret)
        seen_y = flow_again.editor.cursorRect(caret).y()
        scroll.setValue(scroll.maximum())
        app.processEvents()
        moved_y = flow_again.editor.cursorRect(caret).y()
        if moved_y == seen_y:
            raise SystemExit("scrolling did not move the picture with the text")
        flow_backup = flow_db.write_backup(home / "flow-backup.db")
        for widget in (flow_window, flow_again):
            widget.editor.set_guard(True)
            widget.hide()
        flow_db.close()
        flow_restored = Database(flow_backup)
        flow_row = flow_restored.get(flow_note.id)
        if (
            flow_row is None
            or len(unpack_images(flow_row.images)) != 2
            or "AAA" not in flow_row.body
            or "MID" not in flow_row.body
            or "BBB" not in flow_row.body
            or flow_row.body.count("gsnp:") != 2
        ):
            raise SystemExit("backup dropped pictures that sit in the text")
        flow_restored.close()

        file_db = Database(home / "files.db")
        filed = file_db.create_note(body="keep")
        if "10 MB" not in attachment_refusal("notes.txt", ATTACH_MAX_BYTES + 1, 0):
            raise SystemExit("oversize attachment was allowed")
        if attachment_refusal("photo.png", 10, 0) == "":
            raise SystemExit("png attachment was allowed")
        if attachment_refusal("extra.pdf", 20, ATTACH_MAX_COUNT) == "":
            raise SystemExit("too many attachments were allowed")
        payload = pack_attachments(
            [("abcd1234", "wayne.pdf", b"%PDF-1.4 demo"), ("abcd5678", "list.txt", b"one")]
        )
        if unpack_attachments(payload) != [
            ("abcd1234", "wayne.pdf", b"%PDF-1.4 demo"),
            ("abcd5678", "list.txt", b"one"),
        ]:
            raise SystemExit("attachment pack failed")
        old_parts = [b"GSNA", (1).to_bytes(4, "big")]
        old_name = b"wayne.pdf"
        old_data = b"%PDF-1.4 demo"
        old_parts.extend(
            (len(old_name).to_bytes(4, "big"), old_name, len(old_data).to_bytes(4, "big"), old_data)
        )
        old_blob = b"".join(old_parts)
        old_items = unpack_attachments(old_blob)
        if old_items != [("", "wayne.pdf", b"%PDF-1.4 demo")]:
            raise SystemExit(f"old attachment pack {old_items!r}")
        bar_path = home / "bar.db"
        bar_db = Database(bar_path)
        bar_note = bar_db.create_note(body="Hello")
        bar_db.close()
        raw_bar = sqlite3.connect(bar_path)
        raw_bar.execute("UPDATE notes SET attachments = ? WHERE id = ?", (old_blob, bar_note.id))
        raw_bar.execute("DELETE FROM meta WHERE key = 'attachments_inline'")
        raw_bar.commit()
        raw_bar.close()
        moved_db = Database(bar_path)
        moved = moved_db.get(bar_note.id)
        moved_items = [] if moved is None else unpack_attachments(moved.attachments)
        if (
            moved is None
            or not moved.body.startswith("Hello")
            or len(moved_items) != 1
            or moved_items[0][1:] != ("wayne.pdf", b"%PDF-1.4 demo")
            or attachment_mark(moved_items[0][0]) not in moved.body
        ):
            raise SystemExit(
                f"migration lost the note {None if moved is None else moved.body!r} {moved_items!r}"
            )
        moved_db.close()
        stable_db = Database(bar_path)
        stable = stable_db.get(bar_note.id)
        if stable is None or stable.body != moved.body or stable.attachments != moved.attachments:
            raise SystemExit("migration ran twice")
        stable_db.close()
        if not file_db.update_attachments(filed.id, payload):
            raise SystemExit("attachment was not stored")
        file_db.update_body(filed.id, "still keep")
        kept_file = file_db.get(filed.id)
        if kept_file is None or kept_file.attachments != payload or kept_file.body != "still keep":
            raise SystemExit("text save wiped attachments")
        file_backup = file_db.write_backup(home / "files-backup.db")
        file_db.close()
        file_restored = Database(file_backup)
        restored_file = file_restored.get(filed.id)
        if restored_file is None or restored_file.attachments != payload:
            raise SystemExit("backup dropped attachments")
        file_restored.close()
        temp_copy = write_attachment_temp("wayne.pdf", b"%PDF-1.4 demo")
        if temp_copy.name != "wayne.pdf" or temp_copy.read_bytes() != b"%PDF-1.4 demo":
            raise SystemExit("temp attachment name")
        pdf_doc = _doc_with("**Agenda**\nhello")
        pdf_path = home / "out.pdf"
        write_note_pdf(pdf_doc, pdf_path)
        if not pdf_path.read_bytes().startswith(b"%PDF"):
            raise SystemExit("pdf export")
        txt_path = home / "out.txt"
        write_note_txt(pdf_doc.toPlainText(), txt_path)
        if "Agenda" not in txt_path.read_text(encoding="utf-8"):
            raise SystemExit("txt export")

        bare = write_attachment_temp("notes", b"hello")
        if bare.suffix.lower() != ".txt":
            raise SystemExit(f"temp file suffix {bare.name}")
        opened_urls: list[str] = []

        def fake_open(url) -> bool:
            opened_urls.append(url.toLocalFile() if hasattr(url, "toLocalFile") else str(url))
            if os.environ.get("QT_NO_XDG_DESKTOP_PORTAL") != "1":
                raise SystemExit("file open still uses the portal chooser")
            return False

        if open_attachment_file(temp_copy, fake_open):
            raise SystemExit("a failed open looked successful")
        if os.environ.get("QT_NO_XDG_DESKTOP_PORTAL") == "1":
            raise SystemExit("portal skip was left on")
        if not opened_urls or not str(opened_urls[0]).lower().endswith(".pdf"):
            raise SystemExit(f"open url {opened_urls!r}")
        if "Save as" not in OPEN_FAIL_TEXT or "No app found" not in OPEN_FAIL_TEXT:
            raise SystemExit("open failure message")

        from PySide6.QtCore import QPoint
        from PySide6.QtTest import QTest

        for widget in app.topLevelWidgets():
            if isinstance(widget, NoteWindow):
                widget._deleted = True
                widget.editor.set_guard(True)
                widget.hide()
        fix_db = Database(home / "chip-fix.db")
        fix_note = fix_db.create_note(body="hello", x=30, y=30)
        fix_window = Controller(fix_db, note_icon())._create_window(fix_note)
        fix_window._ready = True
        fix_window.show()
        app.processEvents()
        fix_window.resize(490, 340)
        app.processEvents()
        plain_height = fix_window.editor.document().begin().layout().lineAt(0).height()
        sample = home / "wayne.pdf"
        sample.write_bytes(b"%PDF-1.4 demo")
        opened: list[str] = []
        fix_window.open_file = lambda file_id: opened.append(file_id)
        cursor = fix_window.editor.textCursor()
        cursor.movePosition(QTextCursor.MoveOperation.End)
        fix_window.editor.setTextCursor(cursor)
        fix_window.insert_attachment_paths([sample])
        app.processEvents()
        chip_height = fix_window.editor.document().begin().layout().lineAt(0).height()
        if chip_height > plain_height + 1:
            raise SystemExit(f"chip grew the line {chip_height} vs {plain_height}")
        cursor = fix_window.editor.textCursor()
        cursor.movePosition(QTextCursor.MoveOperation.End)
        fix_window.editor.setTextCursor(cursor)
        fix_window.editor.setFocus()
        QTest.keyClick(fix_window.editor, Qt.Key.Key_Return)
        app.processEvents()
        if opened:
            raise SystemExit("enter after a chip opened the file")
        if "\n" not in document_plain(fix_window.editor.document()):
            raise SystemExit(f"enter did not break the line {document_plain(fix_window.editor.document())!r}")
        QTest.keyClick(fix_window.editor, Qt.Key.Key_Z)
        app.processEvents()
        found_z = False
        block = fix_window.editor.document().begin()
        while block.isValid():
            iterator = block.begin()
            while not iterator.atEnd():
                fragment = iterator.fragment()
                if "z" in fragment.text().lower():
                    found_z = True
                    fmt = fragment.charFormat()
                    if fmt.objectType() not in (0, QTextFormat.ObjectTypes.NoObject):
                        raise SystemExit(f"typed text kept the chip format {fmt.objectType()}")
                    if fmt.fontPointSize() != fix_window.font_size:
                        raise SystemExit(f"typed size {fmt.fontPointSize()} expected {fix_window.font_size}")
                    if fmt.verticalAlignment() != QTextCharFormat.VerticalAlignment.AlignBaseline:
                        raise SystemExit(f"typed alignment {fmt.verticalAlignment()}")
                iterator += 1
            block = block.next()
        if not found_z:
            raise SystemExit("text after the chip was not typed")
        fix_window.set_body("hello")
        cursor = fix_window.editor.textCursor()
        cursor.movePosition(QTextCursor.MoveOperation.End)
        fix_window.editor.setTextCursor(cursor)
        fix_window.insert_attachment_paths([sample])
        cursor = fix_window.editor.textCursor()
        cursor.movePosition(QTextCursor.MoveOperation.End)
        cursor.movePosition(QTextCursor.MoveOperation.PreviousCharacter)
        fix_window.editor.setTextCursor(cursor)
        opened.clear()
        QTest.keyClick(fix_window.editor, Qt.Key.Key_Return)
        app.processEvents()
        if opened:
            raise SystemExit("enter before a chip opened the file")
        before = document_plain(fix_window.editor.document())
        if "\n" not in before or not before.endswith("[attachment: wayne.pdf]"):
            raise SystemExit(f"enter before chip {before!r}")
        editor = fix_window.editor
        chip_start = None
        chip_end = None
        block = editor.document().begin()
        while block.isValid() and chip_start is None:
            iterator = block.begin()
            while not iterator.atEnd():
                fragment = iterator.fragment()
                if chip_identity(fragment.charFormat()) is not None:
                    chip_start = fragment.position()
                    chip_end = fragment.position() + fragment.length()
                    break
                iterator += 1
            block = block.next()
        if chip_start is None or chip_end is None:
            raise SystemExit("chip hit test found no chip")
        left_cursor = QTextCursor(editor.document())
        left_cursor.setPosition(chip_start)
        right_cursor = QTextCursor(editor.document())
        right_cursor.setPosition(chip_end)
        left = editor.cursorRect(left_cursor)
        right = editor.cursorRect(right_cursor)
        on_chip = QPoint(int((left.x() + right.x()) / 2), int(left.center().y()))
        after_chip = QPoint(min(editor.viewport().width() - 4, right.x() + 40), int(left.center().y()))
        if not editor.chip_at(on_chip):
            raise SystemExit(f"click on the chip missed {on_chip.x()},{on_chip.y()} {left} {right}")
        if editor.chip_at(after_chip):
            raise SystemExit(f"blank space after the chip opened it {after_chip.x()},{after_chip.y()}")
        fix_window.hide()
        fix_db.close()

    picture = QImage(48, 24, QImage.Format.Format_RGB32)
    picture.fill(QColor("#CC3344"))
    png, reason = png_from_qimage(picture)
    if png is None:
        raise SystemExit(f"picture for pdf {reason}")
    loaded = QImage()
    if not loaded.loadFromData(png, "PNG") or loaded.isNull():
        raise SystemExit("picture for pdf did not load")
    pdf_doc = QTextDocument()
    pdf_doc.setDefaultFont(NOTE_FONT)
    pdf_doc._gsn_pictures = {"abcd1234": loaded}  # noqa: SLF001 - known before the mark is read
    ensure_picture_handler(pdf_doc)
    load_markup(pdf_doc, "See {{gsnp:abcd1234}} this")
    if picture_ids_in_document(pdf_doc) != ["abcd1234"]:
        raise SystemExit("picture was not placed for the pdf")
    picture_pdf = isolate / "picture.pdf"
    plain_pdf = isolate / "plain.pdf"
    write_note_pdf(_doc_with("See this"), plain_pdf)
    write_note_pdf(pdf_doc, picture_pdf)
    picture_bytes = picture_pdf.read_bytes()
    if not picture_bytes.startswith(b"%PDF") or b"/Subtype /Image" not in picture_bytes:
        raise SystemExit("pdf export dropped the picture")
    if picture_pdf.stat().st_size <= plain_pdf.stat().st_size:
        raise SystemExit("pdf with a picture was no larger than text")

    if bullet_indent_value(-1) != 3 or bullet_indent_value(9) != 3:
        raise SystemExit("bullet indent range")
    if bullet_indent_value("lots") != 3 or bullet_indent_value(True) != 3 or bullet_indent_value(2.5) != 3:
        raise SystemExit("bullet indent bad type")
    if bullet_indent_value("4") != 4 or bullet_indent_value("0") != 0:
        raise SystemExit("bullet indent string")
    if bullet_indent_value(0) != 0 or bullet_indent_value(8) != 8:
        raise SystemExit("bullet indent edges")
    if note_name_hint_value(False) is not False or note_name_hint_value(True) is not True:
        raise SystemExit("hint bool")
    if note_name_hint_value("false") is not False or note_name_hint_value("true") is not True:
        raise SystemExit("hint text")
    if note_name_hint_value("yes") is not True or note_name_hint_value(1) is not True:
        raise SystemExit("hint bad value")
    if note_name_hint_value("maybe") is not True:
        raise SystemExit("hint unknown text")
    if BULLET_INDENT_DEFAULT != 3:
        raise SystemExit("bullet indent default")
    areas = [(0, 0, 1920, 1080), (1920, 0, 1920, 1080)]
    if screen_area_for_point(2000, 100, areas) != (1920, 0, 1920, 1080):
        raise SystemExit("menu screen ignored the note")
    if screen_area_for_point(10, 10, areas) != (0, 0, 1920, 1080):
        raise SystemExit("menu screen left the first screen")
    pale = hint_grey(QColor(DEFAULT_BG))
    if _contrast_ratio(pale, QColor(DEFAULT_BG)) < 2.3:
        raise SystemExit("hint grey is too faint on the usual note")
    if _relative_luminance(pale) <= _relative_luminance(QColor("#8A867C")):
        raise SystemExit("hint grey was not lighter")
    for sample in ("#FFFFFF", "#FFE566", "#1C1915", DEFAULT_BG):
        if _contrast_ratio(hint_grey(QColor(sample)), QColor(sample)) < 2.3:
            raise SystemExit(f"hint grey unreadable on {sample}")
    show_easter_egg(None)
    stamp = build_date_text()
    if (APP_DIR / "build_date.txt").is_file():
        if not re.fullmatch(r"\d{1,2} [A-Z][a-z]{2} \d{4}", stamp):
            raise SystemExit(f"build date was not filled in {stamp!r}")
    elif stamp:
        raise SystemExit("source self-test should not carry a build date")
    icon_box = QMessageBox()
    icon_box.setIcon(QMessageBox.Icon.Information)
    icon_box.setText("Where your notes are kept")
    if _message_icon_label(icon_box) is None:
        raise SystemExit("help icon was not found")
    icon_box.deleteLater()
    config_path().parent.mkdir(parents=True, exist_ok=True)
    config_path().write_text(
        json.dumps(
            {
                "notes_dir": "/tmp/keep-notes",
                "backup_dir": "/tmp/keep-back",
                "bullet_indent": 4,
                "note_name_hint": True,
                "_help_bullet_indent": "Spaces before each bullet. 0 = none, 2 = default.",
                "_help_note_name_hint": "old help",
                "keep_me": "yes",
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    migrated = read_config()
    migrated_text = config_path().read_text(encoding="utf-8")
    if not migrated or migrated.get("_broken"):
        raise SystemExit(f"json config did not migrate {migrated!r}")
    if not config_path().with_name("config.json.bak").is_file():
        raise SystemExit("config.json.bak was not kept")
    if "_help_" in migrated_text:
        raise SystemExit("help keys were kept")
    if "keep_me = yes" not in migrated_text or migrated.get("bullet_indent") != "4":
        raise SystemExit(f"migration changed a chosen value {migrated!r} {migrated_text!r}")
    if migrated.get("notes_dir") != "/tmp/keep-notes" or migrated.get("backup_dir") != "/tmp/keep-back":
        raise SystemExit(f"migration lost a folder {migrated!r}")
    if migrated.get("note_name_hint") != "true" or "Spaces before each bullet" not in migrated_text:
        raise SystemExit(f"migration lost the hint or its comment {migrated_text!r}")
    old_values = _json_config_values(
        {"notes_dir": "/tmp/keep-notes", "bullet_indent": 2, "_help_bullet_indent": "old"}
    )
    if old_values.get("bullet_indent") != "3" or "_help_bullet_indent" in old_values:
        raise SystemExit(f"old default indent stayed {old_values!r}")
    chosen_zero = _json_config_values({"notes_dir": "/tmp/keep-notes", "bullet_indent": 0})
    if chosen_zero.get("bullet_indent") != "0":
        raise SystemExit(f"chosen indent was not kept {chosen_zero!r}")
    commented = (
        "# My own note at the top. Do not remove this.\n"
        "\n"
        "notes_dir = /tmp/keep-notes\n"
        "backup_dir = /tmp/keep-back\n"
        "# I like four spaces.\n"
        "bullet_indent = 4\n"
        "keep_me = yes\n"
        "# still mine\n"
    )
    config_path().write_text(commented, encoding="utf-8")
    write_config(Path("/tmp/keep-notes"), Path("/tmp/other-back"))
    after_edit = config_path().read_text(encoding="utf-8")
    for kept_line in (
        "# My own note at the top. Do not remove this.",
        "# I like four spaces.",
        "bullet_indent = 4",
        "keep_me = yes",
        "# still mine",
        "notes_dir = /tmp/keep-notes",
        "backup_dir = /tmp/other-back",
    ):
        if kept_line not in after_edit:
            raise SystemExit(f"write_config lost {kept_line!r} in {after_edit!r}")
    if "note_name_hint = true" not in after_edit or "Faded Note Name" not in after_edit:
        raise SystemExit(f"missing hint was not appended {after_edit!r}")
    if after_edit.count("bullet_indent = ") != 1:
        raise SystemExit(f"bullet indent was written twice {after_edit!r}")
    bad = after_edit.replace("bullet_indent = 4", "bullet_indent = lots", 1).replace(
        "note_name_hint = true", "note_name_hint = maybe", 1
    )
    config_path().write_text(bad, encoding="utf-8")
    if configured_bullet_indent() != 3 or configured_note_name_hint() is not True:
        raise SystemExit("bad config values were not ignored")
    if config_path().read_text(encoding="utf-8") != bad:
        raise SystemExit("bad values were rewritten")
    zero_text = bad.replace("bullet_indent = lots", "bullet_indent = 0", 1).replace(
        "note_name_hint = maybe", "note_name_hint = false", 1
    )
    config_path().write_text(zero_text, encoding="utf-8")
    if configured_bullet_indent() != 0 or configured_note_name_hint() is not False:
        raise SystemExit("chosen indent or hint was not kept")
    if _canonical("- plain") != "- plain" or _canonical("\t- nested") != "\t- nested":
        raise SystemExit(f"zero indent changed the saved bullet {_canonical('- plain')!r}")
    config_path().write_text(
        zero_text.replace("bullet_indent = 0", "bullet_indent = 2", 1),
        encoding="utf-8",
    )
    if configured_bullet_indent() != 2:
        raise SystemExit("a chosen indent of 2 was moved")
    set_config_values({"bullet_indent": "3", "note_name_hint": "true"})
    if configured_bullet_indent() != 3 or configured_note_name_hint() is not True:
        raise SystemExit("settings were not put back for the note tests")

    from PySide6.QtTest import QTest

    batch = Database(isolate / "batch.db")
    batch_controller = Controller(batch, note_icon())
    empty = batch.create_note(body="")
    empty_window = batch_controller._create_window(empty)
    if empty_window.editor._name_hint:
        raise SystemExit("an opened note was treated as new")
    empty_window.enable_name_hint()
    if "Note Name" in dump_markup(empty_window.editor.document()):
        raise SystemExit("hint was saved")
    if empty_window.editor.currentCharFormat().fontWeight() < QFont.Weight.Bold:
        raise SystemExit("new note first line was not bold")
    QTest.keyClicks(empty_window.editor, "Title")
    titled = dump_markup(empty_window.editor.document())
    if "Note Name" in titled or "Title" not in titled:
        raise SystemExit(f"hint leaked into the note {titled!r}")
    QTest.keyClick(empty_window.editor, Qt.Key.Key_Return)
    QTest.keyClicks(empty_window.editor, "next")
    titled = dump_markup(empty_window.editor.document())
    if "\n**next" in titled or titled.endswith("**next**"):
        raise SystemExit(f"second line stayed bold {titled!r}")
    gap = batch.create_note(body="")
    gap_window = batch_controller._create_window(gap)
    gap_window.enable_name_hint()
    QTest.keyClicks(gap_window.editor, "Title")
    QTest.keyClick(gap_window.editor, Qt.Key.Key_Return)
    QTest.keyClick(gap_window.editor, Qt.Key.Key_Return)
    QTest.keyClicks(gap_window.editor, "body")
    gap_plain = document_plain(gap_window.editor.document())
    gap_markup = dump_markup(gap_window.editor.document())
    if gap_plain != "Title\n\nbody":
        raise SystemExit(f"second enter was swallowed {gap_plain!r}")
    if gap_markup != "**Title**\n\nbody":
        raise SystemExit(f"second enter markup {gap_markup!r}")
    cleared = batch.create_note(body="")
    cleared_window = batch_controller._create_window(cleared)
    cleared_window.enable_name_hint()
    QTest.keyClicks(cleared_window.editor, "Title")
    QTest.keyClick(cleared_window.editor, Qt.Key.Key_A, Qt.KeyboardModifier.ControlModifier)
    QTest.keyClick(cleared_window.editor, Qt.Key.Key_Backspace)
    app.processEvents()
    if cleared_window.editor.currentCharFormat().fontWeight() < QFont.Weight.Bold:
        raise SystemExit("first line was not bold after clearing")
    if "Note Name" in dump_markup(cleared_window.editor.document()):
        raise SystemExit("hint was saved after clearing")
    QTest.keyClicks(cleared_window.editor, "Again")
    again = dump_markup(cleared_window.editor.document())
    if "**Again**" not in again or "Note Name" in again:
        raise SystemExit(f"retyped first line was not bold {again!r}")
    already = batch.create_note(body="Already here")
    already_window = batch_controller._create_window(already)
    if already_window.editor._name_hint:
        raise SystemExit("existing note got the hint")
    if dump_markup(already_window.editor.document()) != "Already here":
        raise SystemExit("existing note was restyled")
    parked = batch.create_note(body="parked", x=-8000, y=40, width=420, height=340)
    batch_controller._create_window(parked)
    app.processEvents()
    parked_again = batch.get(parked.id)
    if parked_again is None or parked_again.x != -8000 or parked_again.y != 40:
        raise SystemExit(
            f"slid position was saved {None if parked_again is None else (parked_again.x, parked_again.y)}"
        )
    for index in range(6):
        batch.create_note(body=f"Listed {index}")
    batch.create_note(body="Picnic {{gsnp:abcd1234}} basket")
    batch.create_note(body="{{gsnp:abcd1234}}")
    listing_menu = FittingMenu()
    batch_controller.fill_menu(listing_menu, None)
    listing = listing_menu.findChild(QListWidget, "noteList")
    if listing is None or listing.count() < 6:
        raise SystemExit("note list was not built")
    listed = [listing.item(row).text() for row in range(listing.count())]
    if any("{{gsnp:" in text for text in listed):
        raise SystemExit(f"picture token in the All menu {listed!r}")
    if "Picnic basket" not in listed or "[picture]" not in listed:
        raise SystemExit(f"picture titles {listed!r}")
    row_h = int(getattr(listing, "_gsn_row_h", 0) or 1)
    if listing.height() > row_h * NOTE_LIST_ROWS + 8:
        raise SystemExit(f"note list shows more than 5 rows {listing.height()} {row_h}")
    menu_labels = [action.text() for action in listing_menu.actions()]
    if "Settings file…" not in menu_labels:
        raise SystemExit(f"settings action missing {menu_labels}")
    labelled = [text for text in menu_labels if text]
    if labelled[-5:] != ["Help", "Report a bug or idea", "Support gStone", "About gStone", "Quit"]:
        raise SystemExit(f"menu order {labelled!r}")
    line = batch.create_note(body="word")
    line_window = batch_controller._create_window(line)
    line_window.editor.setFocus()
    edit_menu = QMenu()
    line_window.editor.add_edit_actions(edit_menu)
    shortcuts = {
        action.text(): action.shortcut().toString(QKeySequence.SequenceFormat.PortableText)
        for action in edit_menu.actions()
        if action.text()
    }
    for label, sequence in (
        ("Bold", "Ctrl+B"),
        ("Italic", "Ctrl+I"),
        ("Underline", "Ctrl+U"),
        ("Bullet", "Ctrl+Shift+L"),
        ("Indent", "Ctrl+]"),
        ("Outdent", "Ctrl+["),
    ):
        if shortcuts.get(label) != sequence:
            raise SystemExit(f"menu shortcut {label} was {shortcuts.get(label)!r}")
    if shortcuts.get("Keep on top"):
        raise SystemExit("pin was given a shortcut it does not have")
    edit_menu.show()
    edit_menu.close()
    edit_menu.deleteLater()
    app.processEvents()
    QTest.keyClick(line_window.editor, Qt.Key.Key_A, Qt.KeyboardModifier.ControlModifier)
    QTest.keyClick(line_window.editor, Qt.Key.Key_U, Qt.KeyboardModifier.ControlModifier)
    once = dump_markup(line_window.editor.document())
    if once != "__word__":
        raise SystemExit(f"underline shortcut fired wrong {once!r}")
    QTest.keyClick(line_window.editor, Qt.Key.Key_U, Qt.KeyboardModifier.ControlModifier)
    twice = dump_markup(line_window.editor.document())
    if twice != "word":
        raise SystemExit(f"underline did not turn off {twice!r}")
    QTest.keyClick(line_window.editor, Qt.Key.Key_A, Qt.KeyboardModifier.ControlModifier)
    QTest.keyClick(line_window.editor, Qt.Key.Key_B, Qt.KeyboardModifier.ControlModifier)
    bolded = dump_markup(line_window.editor.document())
    if bolded != "**word**":
        raise SystemExit(f"bold shortcut fired wrong {bolded!r}")
    QTest.keyClick(line_window.editor, Qt.Key.Key_A, Qt.KeyboardModifier.ControlModifier)
    QTest.keyClick(line_window.editor, Qt.Key.Key_Backspace)
    QTest.keyClicks(line_window.editor, "-")
    QTest.keyClick(line_window.editor, Qt.Key.Key_Space)
    QTest.keyClicks(line_window.editor, "one")
    QTest.keyClick(line_window.editor, Qt.Key.Key_Return)
    QTest.keyClicks(line_window.editor, "two")
    bullets = dump_markup(line_window.editor.document())
    if bullets != "   - one\n   - two":
        raise SystemExit(f"enter left the bullet list {bullets!r}")
    QTest.keyClick(line_window.editor, Qt.Key.Key_Return)
    QTest.keyClick(line_window.editor, Qt.Key.Key_Return)
    ended = dump_markup(line_window.editor.document())
    if ended != "   - one\n   - two\n":
        raise SystemExit(f"empty bullet enter {ended!r}")
    label_db = Database(isolate / "labels.db")
    local_now = datetime.now().astimezone().replace(microsecond=0)
    earlier = local_now - timedelta(days=1)
    same_minute = local_now.replace(second=8)
    later_second = local_now.replace(second=41)

    def _utc(stamp: datetime) -> str:
        return stamp.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    today_note = label_db.create_note(body="")
    other_day = label_db.create_note(body="")
    same_a = label_db.create_note(body="Twin")
    same_b = label_db.create_note(body="Twin")
    broken = label_db.create_note(body="")
    unique = label_db.create_note(body="Unique title")
    label_db.conn.execute("UPDATE notes SET created_at = ? WHERE id = ?", (_utc(local_now), today_note.id))
    label_db.conn.execute("UPDATE notes SET created_at = ? WHERE id = ?", (_utc(earlier), other_day.id))
    label_db.conn.execute("UPDATE notes SET created_at = ? WHERE id = ?", (_utc(same_minute), same_a.id))
    label_db.conn.execute("UPDATE notes SET created_at = ? WHERE id = ?", (_utc(later_second), same_b.id))
    label_db.conn.execute("UPDATE notes SET created_at = ? WHERE id = ?", ("not-a-time", broken.id))
    label_db.conn.commit()
    label_menu = FittingMenu()
    Controller(label_db, note_icon()).fill_menu(label_menu, None)
    label_list = label_menu.findChild(QListWidget, "noteList")
    if label_list is None:
        raise SystemExit("time labels were not listed")

    def listed(note_id: int) -> str:
        for row in range(label_list.count()):
            item = label_list.item(row)
            if item is not None and item.data(Qt.ItemDataRole.UserRole) == note_id:
                return item.text()
        raise SystemExit(f"note {note_id} missing from the list")

    today_label = listed(today_note.id)
    other_label = listed(other_day.id)
    if "(#" in today_label or "(#" in other_label:
        raise SystemExit(f"time label kept an id {today_label!r} {other_label!r}")
    if not today_label.startswith("Sticky note, ") or ":" not in today_label:
        raise SystemExit(f"today label {today_label!r}")
    clock = today_label.split(", ", 1)[1]
    if clock.count(":") != 1 or not (clock.endswith("am") or clock.endswith("pm")):
        raise SystemExit(f"today clock {today_label!r}")
    date_bit = f"{earlier.day} {_MONTHS[earlier.month - 1]} "
    if date_bit not in other_label or other_label.count(":") != 1:
        raise SystemExit(f"other day label {other_label!r}")
    second_a = listed(same_a.id)
    second_b = listed(same_b.id)
    if ":08" not in second_a or ":41" not in second_b or second_a.count(":") != 2:
        raise SystemExit(f"seconds were not added {second_a!r} {second_b!r}")
    if listed(broken.id) != f"Sticky note  (#{broken.id})":
        raise SystemExit(f"bad time label {listed(broken.id)!r}")
    if listed(unique.id) != "Unique title":
        raise SystemExit(f"unique title gained a time {listed(unique.id)!r}")
    label_db.close()
    raced = batch.create_note(body="")
    raced_window = batch_controller._create_window(raced)
    QTest.keyClicks(raced_window.editor, "kept")
    batch_controller.flush_all()
    raced_row = batch.get(raced.id)
    if raced_row is None or "kept" not in raced_row.body:
        raise SystemExit(f"shutdown save lost the text {None if raced_row is None else raced_row.body!r}")
    help_text = batch_controller.storage_help_text()
    for banned in ("wayne", "fletch", "BotA", "BotB", "Grox"):
        if banned.lower() in help_text.lower():
            raise SystemExit(f"help text names someone {banned}")
    if "Where your notes are kept" not in help_text or "Save as PDF (keeps pictures)" not in help_text:
        raise SystemExit("help text missing the new wording")
    if "~/.config/gstone/config" not in help_text:
        raise SystemExit(f"help text showed a raw settings path {help_text!r}")
    if "Settings file" not in help_text:
        raise SystemExit("help text missing settings file")
    link_home = isolate / "linkhome"
    linked_docs = link_home / "kDrive" / "Documents"
    linked_docs.mkdir(parents=True)
    docs_link = link_home / "Documents"
    docs_link.symlink_to(linked_docs, target_is_directory=True)
    backup_folder = docs_link / "Gstone Backups"
    backup_folder.mkdir()
    if "kDrive" not in backup_folder.resolve().as_posix():
        raise SystemExit("path test did not follow the link")
    shown_folder = display_configured_path(backup_folder, home=link_home)
    if shown_folder != "~/Documents/Gstone Backups" or "kDrive" in shown_folder:
        raise SystemExit(f"configured path followed a link {shown_folder!r}")
    if "kDrive" in display_configured_path("~/Documents/Gstone Backups", home=link_home):
        raise SystemExit("a tilde path was resolved")
    config_path().write_text(
        f"notes_dir = {backup_folder.as_posix()}\n"
        "backup_dir = ~/Documents/Gstone Backups\n"
        "bullet_indent = 3\n"
        "note_name_hint = true\n",
        encoding="utf-8",
    )
    linked_help = batch_controller.storage_help_text()
    if "kDrive" in linked_help or "~/Documents/Gstone Backups" not in linked_help:
        raise SystemExit(f"help showed a resolved path {linked_help!r}")
    if "Documents/Gstone Backups" not in linked_help:
        raise SystemExit(f"help missed the notes folder {linked_help!r}")
    help_dialog = StorageHelpDialog(batch_controller.storage_facts(), None)
    help_icon = help_dialog.findChild(QLabel, "storageHelpIcon")
    help_ok = help_dialog.findChild(QPushButton, "storageHelpOk")
    help_heading = help_dialog.findChild(QLabel, "storageHelpHeading")
    help_saving = help_dialog.findChild(QLabel, "storageHelpSaving")
    help_paths = help_dialog.findChildren(QLabel, "storageHelpPath")
    if help_icon is None or help_icon.pixmap() is None or help_icon.pixmap().isNull():
        raise SystemExit("help dialog has no note icon")
    if (
        help_ok is None
        or help_ok.text() != "OK"
        or not help_ok.isFlat()
        or not help_ok.icon().isNull()
    ):
        raise SystemExit("help dialog OK button")
    if help_heading is None or help_heading.text() != "Where your notes are kept" or not help_heading.font().bold():
        raise SystemExit("help dialog heading")
    if help_saving is None or help_saving.text() != "Saving a note" or not help_saving.font().bold():
        raise SystemExit("help dialog saving heading")
    if len(help_paths) != 3 or any(path.wordWrap() or "kDrive" in path.text() for path in help_paths):
        raise SystemExit(f"help paths {[path.text() for path in help_paths]!r}")
    help_dialog.deleteLater()
    app.processEvents()

    guide = HelpDialog(None)
    guide_heading = guide.findChild(QLabel, "helpGuideHeading")
    guide_diagram = guide.findChild(QLabel, "helpGuideDiagram")
    guide_text = guide.findChild(QTextBrowser, "helpGuideText")
    guide_ok = guide.findChild(QPushButton, "helpGuideOk")
    if guide_heading is None or guide_heading.text() != "How to use gStone Sticky Notes":
        raise SystemExit("help guide heading")
    if guide_diagram is None or guide_diagram.pixmap() is None or guide_diagram.pixmap().isNull():
        raise SystemExit("help guide has no diagram")
    if guide_text is None or FEEDBACK_ADDRESS not in guide_text.toPlainText():
        raise SystemExit("help guide missing the feedback address")
    if guide_ok is None or guide_ok.text() != "OK":
        raise SystemExit("help guide OK button")
    guide.deleteLater()
    app.processEvents()

    config_file = config_path()
    config_before = config_file.read_bytes() if config_file.is_file() else None
    try:
        saved_only = "\n".join(
            ("\t" * level) + (" " * 5) + f"- level {level}" for level in range(4)
        )
        saved_bullets = saved_only + "\n\t\tplain"
        for indent in (5, 3, 2, 0):
            set_config_values({"bullet_indent": str(indent)})
            if configured_bullet_indent() != indent:
                raise SystemExit(f"bullet indent did not stick {indent}")
            loaded = _doc_with(saved_bullets)
            levels = []
            block = loaded.begin()
            while block.isValid():
                if block.textList() is not None:
                    levels.append(_logical_level(block))
                block = block.next()
            if levels != [0, 1, 2, 3]:
                raise SystemExit(f"bullet levels at indent {indent}: {levels}")
            dumped = dump_markup(loaded)
            if indent == 5 and dumped != saved_bullets:
                raise SystemExit(f"indent 5 did not read back {dumped!r}")
            parsed_levels = [
                parse_line(line)[0] for line in dumped.split("\n") if "- level" in line
            ]
            if parsed_levels != [0, 1, 2, 3]:
                raise SystemExit(f"saved levels at indent {indent}: {parsed_levels} {dumped!r}")
            if not dumped.split("\n")[-1].startswith("\t\tplain"):
                raise SystemExit(f"plain indent changed {dumped!r}")
        set_config_values({"bullet_indent": "2"})
        edited = _doc_with(saved_only)
        cursor = QTextCursor(edited)
        cursor.movePosition(QTextCursor.MoveOperation.End)
        cursor.insertText(" edited")
        edited_dump = dump_markup(edited)
        edited_rows = [parse_line(line) for line in edited_dump.split("\n") if "- level" in line]
        if [row[0] for row in edited_rows] != [0, 1, 2, 3]:
            raise SystemExit(f"edit changed bullet levels {edited_dump!r}")
        if any(not row[2] for row in edited_rows):
            raise SystemExit(f"edit dropped a bullet {edited_dump!r}")
        if not edited_rows[-1][1].endswith("edited"):
            raise SystemExit(f"edit was not saved {edited_dump!r}")
        for level, line in enumerate(line for line in edited_dump.split("\n") if "- level" in line):
            if not line.startswith(("\t" * level) + "  - "):
                raise SystemExit(f"edit saved a gap as a level {edited_dump!r}")
        if parse_line(" " * 8 + "- eight", 0) != (0, "eight", True):
            raise SystemExit("eight spaces before a bullet became a level")
        if parse_line("    plain", 0) != (2, "plain", False):
            raise SystemExit("plain spaces stopped counting as a level")

        other_dir = Path(tempfile.mkdtemp(prefix="gstone-other-"))
        here_dir = Path(tempfile.mkdtemp(prefix="gstone-here-"))
        local_backup = Path(tempfile.mkdtemp(prefix="gstone-local-back-"))
        try:
            other = Database(other_dir / "database" / "notes.db")
            other.create_note(body="from the other computer")
            other.meta_set("backup_dir", "/tmp/other-computer/Gstone Backups")
            other.meta_set("backup_last", "2020-01-01")
            other.conn.commit()
            write_config(here_dir, local_backup)
            bundle = other.write_bundle(other_dir / "move.gstone")
            other.close()
            opened = open_backup(bundle)
            try:
                here = Database(here_dir / "database" / "notes.db")
                here.create_note(body="local note")
                here.meta_set("backup_dir", "/tmp/should-be-replaced")
                here.meta_set("backup_last", "2024-05-01")
                here.conn.commit()
                kept = commit_restore(here, opened, False, None, None)
                if kept.meta_get("backup_dir") != str(local_backup):
                    raise SystemExit(f"restore kept the other backup dir {kept.meta_get('backup_dir')!r}")
                if kept.meta_get("backup_last") != date.today().isoformat():
                    raise SystemExit(f"restore kept the other backup date {kept.meta_get('backup_last')!r}")
                bodies = [note.body for note in kept.all_notes()]
                if bodies != ["from the other computer"]:
                    raise SystemExit(f"restore notes {bodies!r}")
                kept.close()
                reread = Database(here_dir / "database" / "notes.db")
                if reread.meta_get("backup_dir") != str(local_backup):
                    raise SystemExit("backup dir was not saved")
                if reread.meta_get("backup_last") != date.today().isoformat():
                    raise SystemExit("backup date was not saved")
                reread.close()
                config_text = config_path().read_text(encoding="utf-8")
                if str(local_backup) not in config_text or "/tmp/other-computer" in config_text:
                    raise SystemExit("restore No changed this computer's config")
            finally:
                opened.close()
        finally:
            shutil.rmtree(other_dir, ignore_errors=True)
            shutil.rmtree(here_dir, ignore_errors=True)
            shutil.rmtree(local_backup, ignore_errors=True)
    finally:
        if config_before is None:
            config_file.unlink(missing_ok=True)
        else:
            config_file.parent.mkdir(parents=True, exist_ok=True)
            config_file.write_bytes(config_before)

    link_editor = NoteEditor()
    link_editor.setPlainText("plain https://example.com/notes tail")
    link_editor.resize(640, 180)
    link_editor.show()
    app.processEvents()
    link_text = link_editor.document().begin().text()

    def _link_pos(offset: int):
        probe = QTextCursor(link_editor.document())
        probe.setPosition(offset)
        return link_editor.cursorRect(probe).center()

    plain_pos = _link_pos(link_text.index("plain") + 1)
    link_pos = _link_pos(link_text.index("https://") + 4)
    if link_editor.link_hover_tip(link_pos) != "Ctrl+click to open":
        raise SystemExit(f"link tip {link_editor.link_hover_tip(link_pos)!r}")
    if link_editor.link_hover_tip(plain_pos):
        raise SystemExit("plain text grew a link tip")
    link_menu = link_editor.context_menu_at(link_pos)
    plain_menu = link_editor.context_menu_at(plain_pos)
    link_labels = [action.text() for action in link_menu.actions() if action.text()]
    plain_labels = [action.text() for action in plain_menu.actions() if action.text()]
    if not link_labels or link_labels[0] != "Open link":
        raise SystemExit(f"open link was not first {link_labels!r}")
    if "Open link" in plain_labels:
        raise SystemExit(f"open link showed on plain text {plain_labels!r}")
    link_menu.deleteLater()
    plain_menu.deleteLater()
    link_editor.close()
    link_editor.deleteLater()
    app.processEvents()

    mail = feedback_mailto()
    mail_parts = urlparse(mail)
    mail_query = parse_qs(mail_parts.query)
    mail_subject = mail_query.get("subject", [""])[0]
    mail_body = mail_query.get("body", [""])[0]
    if mail_parts.scheme != "mailto" or mail_parts.path != FEEDBACK_ADDRESS:
        raise SystemExit(f"mailto address {mail!r}")
    if mail_subject != f"gStone {APP_VERSION} bug or idea":
        raise SystemExit(f"mailto subject {mail_subject!r}")
    for needed in ("What happened:", "What I expected:", "Steps:", f"Version: {APP_VERSION}"):
        if needed not in mail_body:
            raise SystemExit(f"mailto body missing {needed!r} {mail_body!r}")
    built_for_mail = build_date_text()
    if built_for_mail and built_for_mail not in mail_body:
        raise SystemExit(f"mailto body missing the build date {mail_body!r}")
    if "/home" in mail_body or "notes.db" in mail_body:
        raise SystemExit(f"mailto body has a path {mail_body!r}")

    _check_welcome(app)

    if APP_VERSION != "1.35.1":
        raise SystemExit(f"version constant {APP_VERSION}")
    if FEEDBACK_ADDRESS != "gstoneapps@protonmail.com":
        raise SystemExit(f"feedback address {FEEDBACK_ADDRESS!r}")
    if ABOUT_TAGLINE != "Sticky notes done better for your Linux desktop.":
        raise SystemExit(f"tagline {ABOUT_TAGLINE!r}")
    if ABOUT_CREDIT != "Designed and tested by Fletch.":
        raise SystemExit("credit wording")
    about = AboutDialog(None)
    if about.windowTitle() != "About gStone":
        raise SystemExit(f"about title {about.windowTitle()!r}")
    about_text = {
        "aboutTitle": APP_TITLE,
        "aboutTagline": ABOUT_TAGLINE,
        "aboutCredit": ABOUT_CREDIT,
        "aboutCopyright": ABOUT_COPYRIGHT,
        "aboutLicence": ABOUT_LICENCE,
        "aboutUses": ABOUT_USES,
    }
    for name, expected in about_text.items():
        label = about.findChild(QLabel, name)
        if label is None or label.text() != expected:
            got = None if label is None else label.text()
            raise SystemExit(f"about {name} {got!r}")
    built = build_date_text()
    expected_version = "Version 1.35.1" if not built else f"Version 1.35.1 · built {built}"
    version_label = about.findChild(QLabel, "aboutVersion")
    if version_label is None or version_label.text() != expected_version:
        got = None if version_label is None else version_label.text()
        raise SystemExit(f"about version {got!r}")
    if version_label.property("muted") is not True:
        raise SystemExit("version line is not grey")
    for name in ("aboutCopyright", "aboutLicence", "aboutUses"):
        muted = about.findChild(QLabel, name)
        if muted is None or muted.property("muted") is not True:
            raise SystemExit(f"{name} is not grey")
    title_label = about.findChild(QLabel, "aboutTitle")
    credit_label = about.findChild(QLabel, "aboutCredit")
    if title_label is None or not title_label.font().bold() or credit_label is None or not credit_label.font().bold():
        raise SystemExit("about headings are not bold")
    if "Wayne Fletcher" not in ABOUT_COPYRIGHT or "Wayne Fletcher" in ABOUT_CREDIT:
        raise SystemExit("full name is in the wrong line")
    site = about.findChild(QLabel, "aboutWebsite")
    if ABOUT_SITE != "https://github.com/gstone-apps/gstone-sticky-notes" or "fletchcollective" in ABOUT_SITE:
        raise SystemExit(f"about website url {ABOUT_SITE!r}")
    if site is None or ABOUT_SITE not in site.text() or ">Website<" not in site.text() or not site.openExternalLinks():
        got = None if site is None else site.text()
        raise SystemExit(f"about website {got!r}")
    feedback_line = about.findChild(QLabel, "aboutFeedback")
    if (
        feedback_line is None
        or feedback_line.property("muted") is not True
        or "Bugs and ideas:" not in feedback_line.text()
        or FEEDBACK_ADDRESS not in feedback_line.text()
        or "mailto:" not in feedback_line.text()
        or not feedback_line.openExternalLinks()
    ):
        got = None if feedback_line is None else feedback_line.text()
        raise SystemExit(f"about feedback {got!r}")
    support_line = about.findChild(QLabel, "aboutSupport")
    if (
        support_line is None
        or support_line.property("muted") is not True
        or "Support gStone" not in support_line.text()
        or SUPPORT_URL not in support_line.text()
        or not support_line.openExternalLinks()
        or not SUPPORT_URL.startswith("https://")
    ):
        got = None if support_line is None else support_line.text()
        raise SystemExit(f"about support {got!r}")
    if open_http_url("ftp://example.com") or open_http_url("file:///tmp/notes"):
        raise SystemExit("support opener accepted a non-http address")
    about_ok = about.findChild(QPushButton, "aboutOk")
    about_icon = about.findChild(QLabel, "aboutIcon")
    if about_icon is None or about_icon.pixmap() is None or about_icon.pixmap().isNull():
        raise SystemExit("about dialog has no note icon")
    if about_ok is None or about_ok.text() != "OK" or not about_ok.isFlat() or not about_ok.icon().isNull():
        raise SystemExit("about OK button")

    def _about_label_fits(label: QLabel, point_size: int) -> None:
        font = note_font(point_size)
        font.setBold(True)
        label.setFont(font)
        fit_about_label(label)
        about.adjustSize()
        app.processEvents()
        if not label.wordWrap():
            raise SystemExit(f"{label.objectName()} does not wrap")
        if label.minimumHeight() == label.maximumHeight():
            raise SystemExit(f"{label.objectName()} has a fixed height")
        metrics = QFontMetrics(label.font())
        width = label.width() if label.width() >= 40 else 380
        rect = metrics.boundingRect(0, 0, width, 10000, int(Qt.TextFlag.TextWordWrap), label.text())
        if label.height() < rect.height() or label.height() < metrics.lineSpacing():
            raise SystemExit(
                f"{label.objectName()} clipped at {point_size}pt "
                f"{label.height()} < {rect.height()}"
            )

    about.show()
    app.processEvents()
    for point_size in (12, 28):
        for name in ("aboutTitle", "aboutCredit"):
            sized = about.findChild(QLabel, name)
            if sized is None:
                raise SystemExit(f"about {name} missing for the font check")
            _about_label_fits(sized, point_size)
    about.deleteLater()
    app.processEvents()

    def _egg_open() -> bool:
        return any(isinstance(widget, EasterEgg) for widget in app.topLevelWidgets())

    def _click_icon(make_dialog, icon_name: str, other_name: str) -> None:
        def begin():
            dialog = make_dialog()
            dialog.show()
            app.processEvents()
            icon = dialog.findChild(QLabel, icon_name)
            if icon is None or not icon.isVisible():
                raise SystemExit(f"{icon_name} was not shown")
            return dialog, icon, _egg_requests

        def finish(dialog, started: int, expected: int, detail: str) -> None:
            app.processEvents()
            asked = _egg_requests - started
            if asked != expected:
                raise SystemExit(f"{detail}: egg asked {asked}, wanted {expected}")
            if _egg_open():
                raise SystemExit(f"{detail}: egg window was shown")
            dialog.close()
            dialog.deleteLater()
            app.processEvents()

        dialog, icon, started = begin()
        for _ in range(5):
            QTest.qWait(450)
            QTest.mouseClick(icon, Qt.MouseButton.LeftButton)
        app.processEvents()
        if _egg_requests - started != 1 or _egg_open():
            raise SystemExit(f"{icon_name} five slow clicks asked {_egg_requests - started}")
        QTest.qWait(450)
        QTest.mouseClick(icon, Qt.MouseButton.LeftButton)
        finish(dialog, started, 1, f"{icon_name} slow")

        dialog, icon, started = begin()
        for index in range(5):
            if index % 2:
                QTest.mouseDClick(icon, Qt.MouseButton.LeftButton, delay=0)
            else:
                QTest.mouseClick(icon, Qt.MouseButton.LeftButton, delay=0)
        finish(dialog, started, 1, f"{icon_name} fast")

        dialog, icon, started = begin()
        for _ in range(3):
            QTest.mouseClick(icon, Qt.MouseButton.LeftButton, delay=0)
        finish(dialog, started, 0, f"{icon_name} three")

        dialog, icon, started = begin()
        for _ in range(4):
            QTest.mouseClick(icon, Qt.MouseButton.LeftButton, delay=0)
        QTest.qWait(2100)
        QTest.mouseClick(icon, Qt.MouseButton.LeftButton, delay=0)
        finish(dialog, started, 0, f"{icon_name} pause")

        dialog, icon, started = begin()
        other = dialog.findChild(QLabel, other_name)
        if other is None:
            raise SystemExit(f"{other_name} missing")
        for _ in range(5):
            QTest.mouseClick(other, Qt.MouseButton.LeftButton, delay=0)
        finish(dialog, started, 0, f"{icon_name} not the icon")

    _click_icon(
        lambda: StorageHelpDialog(batch_controller.storage_facts(), None),
        "storageHelpIcon",
        "storageHelpHeading",
    )
    _click_icon(lambda: AboutDialog(None), "aboutIcon", "aboutTitle")
    batch.close()

    sig_home = Path(tempfile.mkdtemp(prefix="gstone-sig-"))
    sig_err = open(sig_home / "err.txt", "w", encoding="utf-8")
    sig_proc = subprocess.Popen(
        [sys.executable, str(Path(__file__).resolve())],
        env={
            **os.environ,
            "HOME": str(sig_home),
            "XDG_CONFIG_HOME": str(sig_home / ".config"),
            "XDG_DATA_HOME": str(sig_home / ".local" / "share"),
            "QT_QPA_PLATFORM": "offscreen",
            "PYTHONDONTWRITEBYTECODE": "1",
        },
        stdout=subprocess.DEVNULL,
        stderr=sig_err,
    )
    sig_db = sig_home / ".local" / "share" / "gstone" / "database" / "notes.db"
    import time

    sig_deadline = time.time() + 20
    while time.time() < sig_deadline and sig_proc.poll() is None and not sig_db.is_file():
        time.sleep(0.05)
    if not sig_db.is_file():
        sig_err.close()
        detail = (sig_home / "err.txt").read_text(encoding="utf-8", errors="replace")[-500:]
        if sig_proc.poll() is None:
            sig_proc.kill()
        raise SystemExit(f"shutdown test did not start {sig_proc.poll()} {detail}")
    sig_proc.send_signal(signal.SIGTERM)
    try:
        sig_code = sig_proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        sig_proc.kill()
        sig_err.close()
        raise SystemExit("SIGTERM did not quit")
    sig_err.close()
    if sig_code != 0:
        detail = (sig_home / "err.txt").read_text(encoding="utf-8", errors="replace")[-500:]
        raise SystemExit(f"SIGTERM exit {sig_code} {detail}")
    sig_config = (sig_home / ".config" / "gstone" / "config").read_text(encoding="utf-8")
    if "bullet_indent = 3" not in sig_config or "restart gStone" not in sig_config:
        raise SystemExit(f"first run config {sig_config!r}")
    if "notes_dir = ~/.local/share/gstone" not in sig_config or "/home/" in sig_config:
        raise SystemExit(f"first run stored a home path {sig_config!r}")

    comment_home = Path(tempfile.mkdtemp(prefix="gstone-comment-"))
    comment_notes = comment_home / ".local" / "share" / "gstone"
    comment_notes.mkdir(parents=True)
    comment_backups = comment_home / "Documents" / "Kept Backups"
    comment_backups.mkdir(parents=True)
    comment_config = comment_home / ".config" / "gstone" / "config"
    comment_config.parent.mkdir(parents=True)
    comment_original = (
        "# My own note at the top. Do not remove this.\n"
        "\n"
        f"notes_dir = {comment_notes}\n"
        f"backup_dir = {comment_backups}\n"
        "# I like four spaces.\n"
        "bullet_indent = 4\n"
        "# still mine\n"
    )
    comment_config.write_text(comment_original, encoding="utf-8")
    comment_err = open(comment_home / "err.txt", "w", encoding="utf-8")
    comment_proc = subprocess.Popen(
        [sys.executable, str(Path(__file__).resolve())],
        env={
            **os.environ,
            "HOME": str(comment_home),
            "XDG_CONFIG_HOME": str(comment_home / ".config"),
            "XDG_DATA_HOME": str(comment_home / ".local" / "share"),
            "QT_QPA_PLATFORM": "offscreen",
            "PYTHONDONTWRITEBYTECODE": "1",
        },
        stdout=subprocess.DEVNULL,
        stderr=comment_err,
    )
    comment_db = comment_notes / "database" / "notes.db"
    comment_deadline = time.time() + 20
    while time.time() < comment_deadline and comment_proc.poll() is None and not comment_db.is_file():
        time.sleep(0.05)
    if not comment_db.is_file():
        comment_err.close()
        detail = (comment_home / "err.txt").read_text(encoding="utf-8", errors="replace")[-500:]
        if comment_proc.poll() is None:
            comment_proc.kill()
        raise SystemExit(f"comment restart did not start {comment_proc.poll()} {detail}")
    comment_proc.send_signal(signal.SIGTERM)
    try:
        comment_code = comment_proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        comment_proc.kill()
        comment_err.close()
        raise SystemExit("comment restart did not quit")
    comment_err.close()
    if comment_code != 0:
        detail = (comment_home / "err.txt").read_text(encoding="utf-8", errors="replace")[-500:]
        raise SystemExit(f"comment restart exit {comment_code} {detail}")
    comment_after = comment_config.read_text(encoding="utf-8")
    if not comment_after.startswith("# My own note at the top. Do not remove this.\n"):
        raise SystemExit(f"restart changed the settings file {comment_after!r}")
    if "notes_dir = ~/.local/share/gstone" not in comment_after:
        raise SystemExit(f"restart did not store the notes folder as ~/ {comment_after!r}")
    if "backup_dir = ~/Documents/Kept Backups" not in comment_after:
        raise SystemExit(f"restart did not store the backup folder as ~/ {comment_after!r}")
    if "/home/" in comment_after or str(comment_home) in comment_after:
        raise SystemExit(f"restart kept a home path {comment_after!r}")
    for kept_comment in ("# I like four spaces.", "# still mine"):
        if kept_comment not in comment_after:
            raise SystemExit(f"restart dropped a comment {kept_comment!r} {comment_after!r}")
    if "note_name_hint = true" not in comment_after or "Faded Note Name" not in comment_after:
        raise SystemExit(f"restart did not append the hint {comment_after!r}")
    if "backup_every_days = " not in comment_after or "Days between automatic backups" not in comment_after:
        raise SystemExit(f"restart did not append the backup interval {comment_after!r}")
    if comment_after.count("bullet_indent = ") != 1 or "bullet_indent = 4" not in comment_after:
        raise SystemExit(f"restart changed the indent {comment_after!r}")

    appdir = os.environ.get("APPDIR", "").strip()
    inside_appimage = False
    if appdir:
        try:
            inside_appimage = Path(__file__).resolve().is_relative_to(Path(appdir).resolve())
        except OSError:
            inside_appimage = False
    if inside_appimage:
        lib_dir = Path(appdir) / "usr" / "lib"
        bundled_names = (
            "libxcb-cursor.so.0",
            "libxcb-icccm.so.4",
            "libxcb-image.so.0",
            "libxcb-keysyms.so.1",
            "libxcb-render-util.so.0",
            "libxcb-xinerama.so.0",
            "libxcb-util.so.1",
            "libxcb-xkb.so.1",
            "libxcb-render.so.0",
            "libxcb-shape.so.0",
            "libxkbcommon.so.0",
            "libxkbcommon-x11.so.0",
            "libdbus-1.so.3",
        )
        missing_bundled = [name for name in bundled_names if not (lib_dir / name).exists()]
        if missing_bundled:
            raise SystemExit(f"bundled libraries missing {missing_bundled}")
        host_libs = (
            "libGL.so.1",
            "libEGL.so.1",
            "libX11.so.6",
            "libxcb.so.1",
            "libglib-2.0.so.0",
            "libfontconfig.so.1",
            "libfreetype.so.6",
        )
        bundled_host = [name for name in host_libs if (lib_dir / name).exists()]
        if bundled_host:
            raise SystemExit(f"host libraries were bundled {bundled_host}")
        for name in bundled_names:
            problem = bundled_library_problem(lib_dir / name)
            if problem:
                raise SystemExit(problem)

    saved_mig = {key: os.environ.get(key) for key in ("HOME", "XDG_CONFIG_HOME", "XDG_DATA_HOME")}
    mig_home = Path(tempfile.mkdtemp(prefix="gstone-migrate-"))
    os.environ["HOME"] = str(mig_home)
    os.environ["XDG_CONFIG_HOME"] = str(mig_home / ".config")
    os.environ["XDG_DATA_HOME"] = str(mig_home / ".local" / "share")
    try:
        if not str(old_backup_dir()).startswith(str(mig_home)):
            raise SystemExit(f"migration test left the throwaway home {old_backup_dir()}")
        legacy_notes = old_notes_dir(mig_home)
        legacy_db = Database(legacy_notes / "database" / "notes.db")
        legacy_db.create_note(body="from-graystone")
        legacy_db.close()
        legacy_backup = old_backup_dir()
        legacy_backup.mkdir(parents=True)
        (legacy_backup / "keep.gstone").write_bytes(b"backup-bytes")
        legacy_cfg = old_config_dir(mig_home)
        legacy_cfg.mkdir(parents=True)
        (legacy_cfg / "config").write_text(
            f"notes_dir = {legacy_notes}\nbackup_dir = {legacy_backup}\n",
            encoding="utf-8",
        )
        migrate_legacy_names(mig_home)
        moved_db_path = notes_db_path(default_notes_dir())
        if not moved_db_path.is_file() or legacy_notes.exists():
            raise SystemExit("old notes folder was not moved")
        moved_db = Database(moved_db_path)
        moved_rows = [note.body for note in moved_db.all_notes()]
        moved_db.close()
        if moved_rows != ["from-graystone"]:
            raise SystemExit(f"moved notes {moved_rows!r}")
        mode = moved_db_path.stat().st_mode & 0o777
        if mode != 0o600:
            raise SystemExit(f"notes file mode {oct(mode)}")
        folder_mode = moved_db_path.parent.parent.stat().st_mode & 0o777
        if folder_mode != 0o700:
            raise SystemExit(f"notes folder mode {oct(folder_mode)}")
        safety_notes = list(legacy_notes.parent.glob("graystone-sticky-notes.safety-*"))
        if len(safety_notes) != 1 or not (safety_notes[0] / "database" / "notes.db").is_file():
            raise SystemExit(f"notes safety copy {safety_notes!r}")
        if legacy_backup.exists() or not (default_backup_dir() / "keep.gstone").is_file():
            raise SystemExit("old backup folder was not moved")
        if (default_backup_dir() / "keep.gstone").read_bytes() != b"backup-bytes":
            raise SystemExit("backup bytes changed")
        safety_backups = list(legacy_backup.parent.glob("Gstone Backups.safety-*"))
        if len(safety_backups) != 1 or not (safety_backups[0] / "keep.gstone").is_file():
            raise SystemExit(f"backup safety copy {safety_backups!r}")
        moved_cfg = read_config()
        stored_backup = "" if not moved_cfg else str(moved_cfg.get("backup_dir", ""))
        stored_notes = "" if not moved_cfg else str(moved_cfg.get("notes_dir", ""))
        if stored_backup != settings_path(default_backup_dir()) or not _same_path(
            Path(stored_backup), default_backup_dir()
        ):
            raise SystemExit(f"backup setting {moved_cfg!r}")
        if stored_notes != settings_path(default_notes_dir()) or not _same_path(
            Path(stored_notes), default_notes_dir()
        ):
            raise SystemExit(f"notes setting {moved_cfg!r}")
        if stored_notes.startswith("/home/") or stored_backup.startswith("/home/"):
            raise SystemExit(f"settings kept a home path {moved_cfg!r}")
        bundle = default_backup_dir() / "fresh.gstone"
        check_db = Database(moved_db_path)
        check_db.write_bundle(bundle)
        check_db.close()
        if (bundle.stat().st_mode & 0o777) != 0o600:
            raise SystemExit(f"backup mode {oct(bundle.stat().st_mode & 0o777)}")

        custom_home = Path(tempfile.mkdtemp(prefix="gstone-custom-"))
        os.environ["HOME"] = str(custom_home)
        os.environ["XDG_CONFIG_HOME"] = str(custom_home / ".config")
        os.environ["XDG_DATA_HOME"] = str(custom_home / ".local" / "share")
        custom_notes = custom_home / "my-notes"
        custom_db = Database(custom_notes / "database" / "notes.db")
        custom_db.create_note(body="stay-put")
        custom_db.close()
        custom_old = old_notes_dir(custom_home)
        parked = Database(custom_old / "database" / "notes.db")
        parked.create_note(body="do-not-move")
        parked.close()
        custom_cfg = config_path()
        custom_cfg.parent.mkdir(parents=True, exist_ok=True)
        custom_cfg.write_text(
            f"notes_dir = {custom_notes}\nbackup_dir = {custom_home / 'elsewhere'}\n",
            encoding="utf-8",
        )
        migrate_legacy_names(custom_home)
        if not custom_old.is_dir() or not (custom_old / "database" / "notes.db").is_file():
            raise SystemExit("a chosen notes folder moved the old tree")
        stayed = Database(custom_notes / "database" / "notes.db")
        stayed_rows = [note.body for note in stayed.all_notes()]
        stayed.close()
        if stayed_rows != ["stay-put"]:
            raise SystemExit(f"chosen notes changed {stayed_rows!r}")

        tag_db = Database(mig_home / "tags.db")
        quiet = tag_db.create_note(body="Shopping: milk")
        if quiet.for_bot is not None:
            raise SystemExit(f"word tag stored while off {quiet.for_bot!r}")
        set_config_values({"word_tags": "false"})
        tag_controller = Controller(tag_db, note_icon())
        quiet_window = tag_controller._create_window(quiet)
        if quiet_window.mark.isVisible():
            raise SystemExit("word tag was shown while off")
        set_config_values({"word_tags": "true"})
        tagged = tag_db.create_note(body="Word: hello")
        if tagged.for_bot != "Word" or tagged.status != "open":
            raise SystemExit(f"word tag was not stored {tagged.for_bot!r} {tagged.status!r}")
        tagged_window = tag_controller._create_window(tagged)
        if not tagged_window.mark.isVisible() or tagged_window.mark.text() != "for Word":
            raise SystemExit(f"word tag was not shown {tagged_window.mark.text()!r}")
        set_config_values({"word_tags": "false"})
        tagged_window.apply_mark(tag_db.get(tagged.id))
        if tagged_window.mark.isVisible():
            raise SystemExit("word tag stayed visible after the setting was turned off")
        kept_tag = tag_db.get(tagged.id)
        if kept_tag is None or kept_tag.for_bot != "Word":
            raise SystemExit("turning the setting off cleared the stored tag")
        quiet_window.hide()
        tagged_window.hide()

        fail_old = mig_home / "working"
        fail_new = mig_home / "broken"
        fail_db = Database(fail_old / "database" / "notes.db")
        fail_db.create_note(body="keep-me")
        source_db = Database(mig_home / "incoming" / "notes.db")
        source_db.create_note(body="incoming")
        source_path = source_db.path
        source_db.close()
        opened_fail = OpenedBackup(database=source_path, config=None)
        fail_dest = fail_new / "database" / "notes.db"
        original_init = Database.__init__

        def failing_init(self, path):
            if Path(path) == fail_dest:
                raise sqlite3.DatabaseError("new folder failed")
            original_init(self, path)

        Database.__init__ = failing_init
        try:
            try:
                commit_restore(fail_db, opened_fail, True, fail_new, mig_home / "backups")
            except sqlite3.DatabaseError as err:
                if "new folder failed" not in str(err):
                    raise
            else:
                raise SystemExit("failed restore did not raise")
        finally:
            Database.__init__ = original_init
        if fail_db.closed:
            raise SystemExit("old notes were closed after a failed restore")
        fail_db.create_note(body="still-saving")
        saved_rows = [note.body for note in fail_db.all_notes()]
        fail_db.close()
        if saved_rows != ["keep-me", "still-saving"]:
            raise SystemExit(f"working folder was not saved {saved_rows!r}")

        closed_db = Database(mig_home / "closed.db")
        closed_note = closed_db.create_note(body="typed")
        closed_controller = Controller(closed_db, note_icon())
        closed_window = closed_controller._create_window(closed_note)
        closed_path = closed_db.path
        closed_db.close()
        closed_path.unlink()
        closed_path.mkdir()
        try:
            closed_window.save_body(show_status=True)
        except SystemExit as err:
            if CLOSED_DATABASE_WARNING not in str(err):
                raise
        else:
            raise SystemExit("closed database save stayed quiet")
        closed_window.save_body(show_status=True)
        closed_window.hide()

        file_note = tag_db.create_note(body="file")
        payload = pack_attachments([("abcd1234", "keep.pdf", b"%PDF-1.4 keep")])
        if not tag_db.update_attachments(file_note.id, payload):
            raise SystemExit("attachment was not stored for cleanup")
        tag_db.update_body(file_note.id, "file {{gsn:abcd1234}}")
        temp_path = write_attachment_temp("keep.pdf", b"%PDF-1.4 keep")
        if temp_path.read_bytes() != b"%PDF-1.4 keep":
            raise SystemExit("temp copy bytes")
        cleanup_opened_temps()
        if temp_path.exists() or temp_path.parent.exists():
            raise SystemExit("temp copy was left behind")
        kept_file = tag_db.get(file_note.id)
        if kept_file is None or kept_file.attachments != payload:
            raise SystemExit("cleanup changed the note")

        temps_before = set(Path(tempfile.gettempdir()).glob("gstone-note-*"))
        picture = QImage(12, 8, QImage.Format.Format_RGB32)
        picture.fill(QColor("#336699"))
        pic_controller = Controller(tag_db, note_icon())
        tiny_gif = bytes((
            0x47, 0x49, 0x46, 0x38, 0x39, 0x61, 0x01, 0x00, 0x01, 0x00, 0x80, 0x00, 0x00,
            0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x21, 0xF9, 0x04, 0x01, 0x00, 0x00, 0x00, 0x00,
            0x2C, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x02, 0x02, 0x44, 0x01, 0x00, 0x3B,
        ))
        for label, fmt, suffix in (("png", "PNG", ".png"), ("jpg", "JPG", ".jpg"), ("gif", "GIF", ".gif"), ("webp", "WEBP", ".webp")):
            if label == "gif":
                raw_pic = tiny_gif
            else:
                encoded = QBuffer()
                encoded.open(QBuffer.OpenModeFlag.WriteOnly)
                if not picture.save(encoded, fmt):
                    raise SystemExit(f"{label} encode failed")
                raw_pic = bytes(encoded.data())
            pic_file = mig_home / f"sample{suffix}"
            pic_file.write_bytes(raw_pic)
            pic_note = tag_db.create_note(body=label)
            pic_window = pic_controller._create_window(pic_note)
            pic_mime = QMimeData()
            pic_mime.setUrls([QUrl.fromLocalFile(str(pic_file))])
            pic_window.editor.insertFromMimeData(pic_mime)
            pic_row = tag_db.get(pic_note.id)
            pic_plain = document_plain(pic_window.editor.document())
            if pic_row is None or label not in pic_plain or len(unpack_images(pic_row.images)) != 1:
                raise SystemExit(f"{label} was not kept in the note")
            pic_window.editor.set_guard(True)
            pic_window.hide()
        shot_note = tag_db.create_note(body="shot")
        shot_window = pic_controller._create_window(shot_note)
        shot_mime = QMimeData()
        shot_buf = QBuffer()
        shot_buf.open(QBuffer.OpenModeFlag.WriteOnly)
        if not picture.save(shot_buf, "PNG"):
            raise SystemExit("screenshot encode failed")
        shot_mime.setData("image/png", QByteArray(bytes(shot_buf.data())))
        shot_window.editor.insertFromMimeData(shot_mime)
        shot_row = tag_db.get(shot_note.id)
        if shot_row is None or "shot" not in document_plain(shot_window.editor.document()) or len(unpack_images(shot_row.images)) != 1:
            raise SystemExit("screenshot was not kept in the note")
        drag_note = tag_db.create_note(body="drag")
        drag_window = pic_controller._create_window(drag_note)
        drag_file = mig_home / "dragged.png"
        drag_file.write_bytes(bytes(shot_buf.data()))
        drag_mime = QMimeData()
        drag_mime.setUrls([QUrl.fromLocalFile(str(drag_file))])
        drag_window.editor.dropEvent(
            QDropEvent(
                QPointF(8, 8),
                Qt.DropAction.CopyAction,
                drag_mime,
                Qt.MouseButton.LeftButton,
                Qt.KeyboardModifier.NoModifier,
            )
        )
        drag_row = tag_db.get(drag_note.id)
        if drag_row is None or "drag" not in document_plain(drag_window.editor.document()) or len(unpack_images(drag_row.images)) != 1:
            raise SystemExit("dragged image was not kept in the note")
        shot_window.hide()
        drag_window.hide()
        saved_desk = os.environ.get("XDG_CURRENT_DESKTOP")
        os.environ["XDG_CURRENT_DESKTOP"] = "i3"
        hidden_menu = FittingMenu()
        tag_controller.fill_menu(hidden_menu, None)
        hidden_labels = [action.text() for action in hidden_menu.actions() if action.text()]
        os.environ["XDG_CURRENT_DESKTOP"] = "ubuntu:GNOME"
        shown_menu = FittingMenu()
        tag_controller.fill_menu(shown_menu, None)
        shown_labels = [action.text() for action in shown_menu.actions() if action.text()]
        if saved_desk is None:
            os.environ.pop("XDG_CURRENT_DESKTOP", None)
        else:
            os.environ["XDG_CURRENT_DESKTOP"] = saved_desk
        if any(text.startswith("Start at login") for text in hidden_labels):
            raise SystemExit(f"login item shown on i3 {hidden_labels!r}")
        if "Start at login" not in shown_labels or "Start at login (systemd)" in shown_labels:
            raise SystemExit(f"login item missing for GNOME {shown_labels!r}")
        temps_after = set(Path(tempfile.gettempdir()).glob("gstone-note-*"))
        if temps_after - temps_before:
            raise SystemExit(f"picture insert left a temp copy {temps_after - temps_before}")
        tag_db.close()
    finally:
        for key, value in saved_mig.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value

    load_error = qt_load_error_text(
        ImportError(
            "libxkbcommon-x11.so.0: cannot open shared object file: No such file or directory"
        )
    )
    if "libxkbcommon-x11.so.0" not in load_error or "needs PySide6" in load_error:
        raise SystemExit(f"Qt load error hid the library {load_error!r}")
    if settings_path(isolate / "Documents" / "GStone Backups") != "~/Documents/GStone Backups":
        raise SystemExit("a home path was not stored as ~/")
    if settings_path(Path("/tmp/keep-notes")) != "/tmp/keep-notes":
        raise SystemExit("a path outside home was rewritten")
    saved_portal = {
        key: os.environ.get(key) for key in ("APPDIR", "XDG_DATA_DIRS", "HOME")
    }
    try:
        os.environ.pop("APPDIR", None)
        os.environ.pop("XDG_DATA_DIRS", None)
        os.environ["HOME"] = str(isolate)
        if prepare_desktop_portal() != "gstone":
            raise SystemExit("desktop id changed with no desktop file")
        menu = isolate / ".local" / "share" / "applications" / "sticky-notes.desktop"
        menu.parent.mkdir(parents=True, exist_ok=True)
        menu.write_text("[Desktop Entry]\nType=Application\nName=gStone\nExec=gstone\n", encoding="utf-8")
        if prepare_desktop_portal() != "sticky-notes":
            raise SystemExit("source install desktop id did not match sticky-notes.desktop")
        portal_dir = Path(tempfile.mkdtemp(prefix="gstone-portal-"))
        share = portal_dir / "usr" / "share"
        desktop = share / "applications" / "gstone.desktop"
        desktop.parent.mkdir(parents=True)
        desktop.write_text(
            "[Desktop Entry]\nType=Application\nName=gStone Sticky Notes\nExec=gstone\n",
            encoding="utf-8",
        )
        os.environ["APPDIR"] = str(portal_dir)
        os.environ["XDG_DATA_DIRS"] = "/usr/share"
        if prepare_desktop_portal() != "gstone":
            raise SystemExit("AppImage desktop id did not match gstone.desktop")
        data_dirs = os.environ.get("XDG_DATA_DIRS", "")
        if not data_dirs.startswith(str(share) + ":"):
            raise SystemExit(f"portal cannot see the desktop file {data_dirs!r}")
    finally:
        for key, value in saved_portal.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value

    release_attachment_clipboard()
    print("self-test ok")
    probe = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), "--quit-probe"],
        env={**os.environ, "QT_QPA_PLATFORM": "offscreen", "PYTHONDONTWRITEBYTECODE": "1"},
        capture_output=True,
        text=True,
        timeout=20,
        check=False,
    )
    if probe.returncode != 0 or "quit-probe ok" not in probe.stdout:
        raise SystemExit(f"quit probe failed {probe.returncode}\n{probe.stdout}\n{probe.stderr}")
    return 0


def run_quit_probe() -> int:
    """Close the oldest of four notes and require the event loop to end."""
    os.environ.setdefault("QT_QPA_PLATFORM", "offscreen")
    app = QApplication(sys.argv)
    app.setQuitOnLastWindowClosed(False)
    with tempfile.TemporaryDirectory() as tmp:
        db = Database(Path(tmp) / "notes.db")
        controller = Controller(db, note_icon())
        notes = [db.create_note(body=str(i), x=80 + i * 30, y=90) for i in range(1, 5)]
        windows = [controller._create_window(note) for note in notes]
        app.processEvents()
        windows[1].close()
        app.processEvents()
        if len(db.all_notes()) != 4:
            print(f"close added a note {len(db.all_notes())}")
            return 1
        closed = db.get(notes[1].id)
        if closed is None or not closed.dismissed:
            print("closed note was not kept")
            return 1
        if not windows[0].isVisible() or not windows[2].isVisible() or not windows[3].isVisible():
            print("closing one note closed the others")
            return 1
        QTimer.singleShot(0, windows[0].close)
        code = app.exec()
        visible = [window for window in windows if isValid(window) and window.isVisible()]
        if visible:
            print(f"still visible {len(visible)}")
            return 1
        if len(db.all_notes()) != 4:
            print(f"quit added a note {len(db.all_notes())}")
            return 1
        for note in db.all_notes():
            if note.id == notes[1].id:
                continue
            if note.dismissed:
                print(f"quit dismissed note {note.id}")
                return 1
        db.close()
    print("quit-probe ok", code)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Desktop sticky notes stored in a SQLite file.")
    parser.add_argument("--self-test", action="store_true", help="check storage and formatting, then exit")
    parser.add_argument("--where", action="store_true", help="print the notes file and exit")
    parser.add_argument("--quit-probe", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if args.where:
        print(configured_db_path())
        return 0
    if args.quit_probe:
        return run_quit_probe()
    if args.self_test:
        return run_self_test()
    return run_app()


if __name__ == "__main__":
    raise SystemExit(main())
