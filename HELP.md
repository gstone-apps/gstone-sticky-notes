# gStone Sticky Notes - Help

Your notes stay on this computer and nothing is sent anywhere.

![How gStone Sticky Notes works: write a note, stick it on your desktop, it saves automatically, and it comes back where you left it.](docs/diagrams/how-it-works.png)

## Getting started

1. Download the AppImage from Releases.
2. Right-click it, open Properties, and tick **Allow executing as program**.
3. Double-click it to start.
4. Type on the note. It saves as you type, and it opens in the same place next time.

You can change the note colour and the text colour on each note.

To open this guide from the app, click the tray icon or **All**, then choose **Help**.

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

Bugs and ideas: gstoneapps@protonmail.com

A tip is welcome but never expected: [Ko-fi](https://ko-fi.com/fletchgstoneapps)

Designed and tested by Fletch.
Copyright (C) 2026 Wayne Fletcher. GNU GPL v3 or later.
