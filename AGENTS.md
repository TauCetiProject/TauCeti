# Working in Tau Ceti

This is the AI-owned code repo of Tau Ceti. Read `README.md` for what the project is and how
the three repos fit together; this file only adds the contract for agents working here.

## Before you write code

**Read the roadmap first.** The roadmaps live in the separate
[TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap) repo. The roadmap gates
*new* mathematics: only add a new mathematical declaration (definition, theorem, instance,
notation) or file when it advances a specific roadmap target, or supplies a prerequisite that a
specific target needs. If something you want to build is not on the roadmap — whether a human
asked for it or you found the gap yourself — select a target supported by the existing roadmaps instead. If your own PR's roadmap fit remains
contested after its bounded repair attempts, close it with an explanation so a fresh attempt can try again. Never
open a PR or an issue in TauCetiRoadmap yourself.

Improving code that already exists is **always in scope** and needs no roadmap entry:
refactoring, simplifying proofs, fixing or modestly generalising an existing lemma (without
expanding the project's mathematical scope), relocating a misplaced declaration, adopting a
cleaner idiom, and documenting existing code are all welcome at any time. The roadmap conditions
what new mathematics gets *added*, not whether already-merged code may be made better.

Every pull request description must also contain one standalone attribution line:

```text
Roadmap: CanonicalAreaName
```

or:

```text
Roadmap: none
```

Use the canonical roadmap directory name. This is attribution, not authorization: new
mathematics must still cite the exact roadmap file and target it advances, while a refactor
needs no fresh roadmap claim but should name the one roadmap chiefly motivating it. Use
`Roadmap: none` for genuinely general, cross-cutting, infrastructure, or dependency work.
Do not infer the association from a `TauCeti/` directory name; code organization and roadmap
scope do not coincide.

Every pull request description must also carry a completed quality pass: the `Quality pass:`
block of [`.github/pull_request_template.md`](.github/pull_request_template.md), one line per
check, after running the checks that the template explains over every declaration the PR adds or
changes. GitHub fills the template in only for PRs opened in the browser or interactively;
`gh pr create --body` and the API do not, so read it and copy the block into your description
yourself. When later commits add or change declarations, for instance to answer review findings,
run the checks again over those and update the block (`gh pr edit <number> --body-file <file>`).
The `quality-pass` review angle checks it.

## The rules of the repo

- `main` is always green. CI builds against pinned Mathlib and enforces: no `sorry`, no
  axioms beyond `propext`, `Classical.choice`, `Quot.sound` (so no `native_decide`), no
  `meta import`, and the Mathlib linter set (style, file length, no `maxHeartbeats`
  overrides). Do not try to disable these.
- Content CI verifies the mathematics. Regression tests of CI tooling belong with the
  shared tooling in TauCetiTools and run in its CI. Never make content builds, audits, lint,
  merge statuses, or cache
  publication depend on infrastructure test suites. Runtime checks needed to establish
  a safe sandbox and validate the actual candidate remain part of content CI.
- Prefer named definitions, abbreviations, and lemmas to custom term syntax. Local tactic
  macros should remove substantial repeated proof machinery, rather than just shorten a
  couple of small proofs. Keep macro hygiene enabled: `set_option`, including
  `set_option hygiene false`, is forbidden anywhere in library code, except for the whole-line
  `set_option doc.verso true` described under Verso docstrings below. Heartbeat-measurement
  syntax (`guard_min_heartbeats`, `#count_heartbeats`, and `#count_heartbeats!`) belongs in
  tooling rather than library code; some command forms disable limits internally. The source
  guard conservatively includes strings, qualified/quoted names, and comments containing
  double quotes, because interpolation can confuse the approximate lexer. Put explanatory
  references in comments without double quotes. A local syntax rule needed for elaboration performance
  should document the concrete need at its declaration.
- The same source guard rejects explicit meta/unsafe declarations, elaborators, initializers,
  run_cmd/run_elab/run_tac/run_meta/by_elab and #eval execution, manual initializer and
  elaborator/tactic/macro registrations, and nonlocal macros.
  Local macro and macro_rules definitions remain allowed, including existing local syntax needed
  for elaboration performance. Their bodies still require review: this is a conservative token
  check, not a parser or a guarantee that local macros contain no metaprogramming.
  Write the local modifier after whitespace, a comment boundary, or a closing attribute bracket;
  source text inside comments, literals, or longer identifiers cannot supply this exception.
  The import-header guard also rejects direct Lean, Lake, and Mathlib.Lean implementation imports;
  use mathematical modules and Mathlib tactic imports instead. Neither guard loads candidate code.
- Verso docstrings: modules are being converted one at a time. A converted module has the line
  `set_option doc.verso true` at column 0, after its imports and before its module docstring
  (the source guard allows exactly this line, never the `... in` form). In such a module every
  code span in a docstring needs a role, or the build fails: `{name}` for a constant,
  `{lean}` for a term (declaration variables are in scope), `{tactic}`, `{module}`, or
  `{lit}` for literal text. Maths is LaTeX, `` $`x^2` `` inline and `` $$`\sum_i i` ``
  displayed. Emphasis is `_italic_` and `*bold*` (Markdown's `*italic*` and `**bold**` change
  meaning). A docstring that names a declaration of its own module that is declared after it
  writes `` {forward}`TauCeti.Foo.bar` `` and adds `import scripts.DocRoles`; the audit checks
  these once everything is built, and doc-gen4 links them. Citations are
  `{cite "key"}[text]`, and tables go in a `table` code block. Read
  [docs/verso-docstrings.md](docs/verso-docstrings.md) before converting a module: it lists the
  remaining rules and the mistakes that compile but render wrongly.
- Import privately by default. For an import you add, write `import X`, and `public import X` only
  when the file's public part uses `X`: a statement or signature (`variable` lines, structure
  fields and the instances a statement needs included), or an exposed body. The body of an
  `abbrev`, or of an `instance` of a class that is not a `Prop`, is exposed unless marked
  `@[no_expose]`; the body of a `def` is exposed when it, or the section around it, is marked
  `@[expose]`. Proofs, unexposed bodies and `private` declarations can use a plain import. Lean
  reports an error when a plain import is not enough, but for a type used in a `variable` line
  the message can be just "declaration uses `sorry`".
  A plain import does not pass `X` on, so a change to `X` does not by itself rebuild the files
  that reach `X` only through that import. For the same reason, import `X` yourself when you
  reach it only through other files' plain imports, but not when a `public import` already
  brings it. Leave existing imports as they are unless the PR is about them.
- One topic per PR. Ship a prerequisite refactor as its own PR.
- Stacked PRs are prohibited, including drafts and PRs labelled keep/hold/human.
  Wait for each prerequisite to land on main before opening its dependent PR;
  then rebase onto current main and include only the new work. Targeting main
  while carrying another unmerged PR's commits or content is still stacking.
  The trusted [no-stacking policy](https://github.com/TauCetiProject/TauCetiTools/blob/main/tauceti_tools/assets/scripts/stack-policy.md) comments and closes
  confirmed stacks without deleting their branches. Ordinary independent PRs
  may touch the same files or share roadmap areas.
- Tau Ceti does not preserve backwards compatibility. When declarations or modules are moved,
  renamed, replaced, or deleted — including when Mathlib supersedes them — update every
  in-repository use and remove the obsolete names and module paths in the same PR. Do not add or
  retain anything whose only purpose is compatibility: aliases, wrapper declarations, forwarding
  import modules, deprecated shims (including `deprecated_module`), or duplicate theorem names.
  External users of an older revision must update to the canonical API on current `main`;
  breaking their source compatibility is not a reason to keep an obsolete surface.
- `TauCeti/` is the only place code goes, and what goes there is mathematics, not
  metaprogramming: Lean meta code is human-owned and lives in `scripts/`, which is why the
  `meta import` guard above exists. `scripts/`, `.github/`, and the lakefile
  (`lakefile.toml`/`lakefile.lean`) are human-owned. The two Lake *pins* —
  `lake-manifest.json` and `lean-toolchain` — are an exception: a **forward-only** bump of
  them (Mathlib moving forward on the branch the lakefile nominates, with the toolchain moving
  monotonically forward) is machine-validated by the `bump-guard` check and is welcome, but
  never edit the lakefile or move a pin backward. Mathlib's lakefile `rev` must always remain
  `master`; `lake-manifest.json` alone records the exact commit used by dependency bump repair PRs.
- **Never delete a PR's human-owned changes to get it past the build gate.** When a PR
  *intentionally* touches `scripts/`, `.github/`, or the lakefile (for example, a PR that adds
  a new CI check), those changes are the deliverable, not an obstacle. The gate routes such a
  PR to a human on purpose; the correct response is to wait for that human review and merge,
  never to strip the human-owned files so the PR looks auto-mergeable — that throws away the
  work the PR exists to do. This binds automated fix/review agents too: if a PR carries
  human-owned changes, leave it alone (skip it) rather than "fixing" it toward auto-merge.
- **Do not `--admin`-merge AI-authored PRs.** Landing a PR is the review pipeline's job: it
  merges only once every rubric is green (and, for `TauCeti/`-only diffs, CI is green). Using an
  admin override to bypass that gate — even when the reviews have not been run — defeats the
  project's quality control. If the pipeline is not producing verdicts, leave the PR for the
  reviewers or a human; never force it through. Only scoreboards posted by members of
  `@TauCetiProject/reviewers`, or by the review Apps `tauceti-review-bot[bot]` and
  `tauceti-review-poster[bot]`, count (`COORDINATION.md` Section 2 has the one exception, for
  boards that predate the rule), so a review you run from any other account changes nothing.

## How review works

Open a PR. After CI passes, AI review agents judge it against the rubrics in
[TauCetiReview](https://github.com/TauCetiProject/TauCetiReview) (correctness, reuse, API,
naming, placement, proofs, and more) and post `approve` / `request_changes` / `block`
verdicts. Those agents run as members of `@TauCetiProject/reviewers` (by invitation) and post
under a member's account or one of the two review Apps; the merge queue ignores a scoreboard
anyone else posts, with the exception in `COORDINATION.md` Section 2 for boards that predate the
rule. Address their findings and push. CI does not trigger reviews at present, and commenting
`/review` does nothing: reviewers' workers run `tauceti-review` from the command line and pick
up new PRs and new commits themselves, with no fixed delay. A team member can get a review
sooner by running `tauceti-review` themselves; see README.md.

If two findings contradict — one requires X while another requires not-X, or a later round
reverses a change an earlier finding required — do not silently satisfy one and let the other
re-fire. Contest one of the threads, link the conflicting one, and quote its wording (rubric
and round). Explain why both cannot hold. Show the contradiction; do not just assert one.

When every rubric approves on the current commit and the PR changes only `TauCeti/` (with CI
green), the merge queue (gerat) **admits it automatically**; no command is needed. A PR that *also*
changes `lake-manifest.json` and/or `lean-toolchain` is admitted too, but only once the
`bump-guard` check confirms it is a forward-only bump and the sandboxed build passes against the
new pins. A PR that touches any other human-owned path (`scripts/`, `.github/`, or the lakefile)
always needs a human review, given by a repository admin's `gerat r+` comment. That approval is
the admin's: an agent posts it only on that admin's explicit instruction. The review pipeline is
sandboxed so it can run on untrusted PRs; see
[`SECURITY.md`](https://github.com/TauCetiProject/TauCetiReview/blob/main/SECURITY.md) in
TauCetiReview.

## After admission

- The `bors-staging` label means the PR is in a staging batch. What lands is the approved revision
  (rebased onto main, and repaired by the queue if the batch needs it), never commits pushed later:
  **do not push to a PR in staging**, because those commits will not land with it. Open a
  follow-up PR after it lands.
- The queue posts one status comment per approved head ("Merge queue (gerat): ...") and edits it
  as the PR moves; it links to the PR's live progress page,
  `https://ci-data.taucetiproject.org/queue/pr/<number>`, which you can fetch without JavaScript.
- A landed PR is closed with the title prefix `[Merged by Bors] - ` (an older name for the queue).
  bors-ng itself is retired; `bors.taucetiproject.org` is served by gerat.
