# gStone Sticky Notes - Help

Your notes stay on this computer and nothing is sent anywhere.

## Getting started

Download the AppImage from Releases, right-click it, open Properties, and tick **Allow executing as program**. Then double-click it to start.

Notes save as you type and reopen where you left them. You can change the note and text colours on each note.

To start the app when you log in, open the All menu and choose **Start at login**.

## Formatting

- Bold: the B button, or Ctrl+B
- Italic: Ctrl+I
- Underline: Ctrl+U, or right-click and choose Underline
- Change the font size on each note
- Type `-` then Space to start a bullet. Tab indents it further

## Pictures and files

Paste a screenshot (Ctrl+V) or drop an image onto a note. Large pictures are shrunk. A note can hold four pictures.

Drop a `.txt` or `.pdf` onto a note, or right-click and choose **Attach file**. Click the chip to open it, or right-click to save a copy or remove it. A note can hold ten files, each up to 10 MB.

Right-click a note and choose **Save as TXT** or **Save as PDF**. The PDF keeps pictures and formatting; the text file is plain words only.

## Links

Type or paste a web address. It becomes a clickable link.

## Pinning and finding notes

The pin button keeps that note above other windows. Use the same button, or the right-click menu, to turn this off.

To find a note, left-click the tray icon or open the **All** menu. Every note is listed there.

## Closing

One note is the master note, marked "closes all" in All. Close it to save everything and quit. Close any other note and only that window goes away. It stays in All, off the desktop, until you open it again.

## Backups and restore

From All you can back up, restore, and change backup settings.

Automatic backups usually run every 7 days (you can choose 1 to 7) into `~/Documents/GStone Backups`. Only the last seven automatic copies are kept.

Each backup includes your notes and settings. Restore asks first, and writes a safety copy of what you have now.

## Settings file

A few extra settings live in `~/.config/gstone/config`. Open it from All, then **Settings file**.

You can change where notes and backups are kept, how often automatic backups run, bullet indent, and whether a new note shows the faded Note Name hint. Change a value, save the file, then restart gStone.

Notes are kept in `~/.local/share/gstone`.

## Limits

There is no cap on the number of notes, only disk space. One note can hold at most 4 pictures and 10 attached TXT or PDF files of 10 MB each.

## Feedback

Bugs and ideas: gstonestickynotes@proton.me

A tip is welcome but never expected: [Ko-fi](https://ko-fi.com/fletchgstoneapps)

Designed and tested by Fletch, built with the help of Manny and AI coding tools.
Copyright (C) 2026 Wayne Fletcher. GNU GPL v3 or later.
