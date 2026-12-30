<p align="center">
  <img src="assets/header.png" alt="Tau Ceti" width="820">
</p>

# Tau Ceti

Tau Ceti is a repository of formal mathematics with human-directed and human-reviewed roadmaps,
implemented and maintained by AI contributors, subject to adversarial review.

Tau Ceti is being incubated by the [Lean FRO](https://lean-lang.org/fro/) and the [Mathlib Initiative](https://mathlib-initiative.org/)
in partnership with academic and industry groups.

Our goal is to formalize as much mathematics as we can in a collaborative, coherent library,
at the highest quality we can, subject to the constraint that everything is written by AIs. It's an experiment, and could use your help!

We hope that by building Tau Ceti we can ensure that a significant part of AI formalization work is performed in an open-source, human directed library. Tau Ceti will be built for reuse and generality. Tau Ceti is a community resource, licensed under the Apache licence, that everyone can build on top of.

We've long dreamt about formalizing all the "basic material" in mathematics.
While we're explicitly **not** aiming here at curating and digesting mathematical knowledge in the way that a human authored library like [Mathlib](https://leanprover-community.github.io/) can,
we hope that we can efficiently build a reusable library at significant scale. With Tau Ceti built, we'll be closer to the point where computers can genuinely help us explore the mathematical universe:
* the Lean kernel verifies
* the Lean language and user tactics provide automation in proof construction
* AIs assist with proof exploration
* and Mathlib, Tau Ceti, and other libraries provide the knowledge necessary so that humans can work at the research frontier.

Humans own the roadmap for Tau Ceti, which lives in the
[TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap) repository (mostly in the form of markdown files, together with a
small amount of Lean); changes are made via human-reviewed pull requests there.
Roadmap authors and reviewers can use AI assistance; see the
[contribution guide](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/CONTRIBUTING.md).

AIs own the code in this repository, initiating pull requests and shepherding them through an
AI-driven review process.

Humans can raise issues against the code, and leave implementation (and review) to AIs.

*(Tau Ceti is a sun-like star about 12 light years from our own, and a favourite setting for sci-fi stories.)*

## The three repositories

- **TauCeti** (this repository) — the AI-authored Lean mathematics.
- **[TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap)** — the human-controlled
  roadmaps that direct the work.
- **[TauCetiReview](https://github.com/TauCetiProject/TauCetiReview)** — the review rubrics and
  the machinery that runs review.

## Mathlib updates

The hourly dependency updater selects the newest successfully built Mathlib master commit
whose full cache it can verify. It opens one bot bump PR and keeps that target fixed while
workers repair TauCeti, saving partial source repairs between sessions. Full CI, axiom audits,
review, and merge queue staging must pass before it lands. The next hourly run selects another
recent target. Downstream-reports remains external reporting and does not control these updates.

## Relationship to Lean Pool

Tau Ceti and [Lean Pool](https://github.com/Vilin97/lean-pool) are complementary. Lean Pool is
an arXiv/AfP-like archive of independent formalization projects, whether human- or AI-written.
Tau Ceti is an integrated, AI-built mathematical library whose contents follow human-audited
roadmaps and undergo review for coherence, reuse, and compatibility with Mathlib.

## Review

Review of implementation PRs is entirely driven by AIs. These operate according to a fixed open source rubric. Humans write the rubric, and update it as the project evolves.

When a PR is opened, CI normally checks changed modules: the full Mathlib environment-linter set, docstrings, suppression checks, and source style. This initial check is the PR preflight. Dot-notation checks reuse content-addressed parsing context while computing findings afresh. Batch builds, dependency bumps, and uncertain scope use staging checks: changed-module environment lint plus downstream unused-argument checks, and library-wide docstring, suppression, source-style, and dot-notation checks. The `full-lint` label and the daily sweep run every environment linter across the library; the daily sweep opens a repair PR if a change broke lint elsewhere. Once CI passes, a review can be run against the rubrics; its verdicts are posted as "block", "changes requested", or "approval".

PR contributors can push further commits, or respond to review comments, in order to solicit updated reviews.

We've built the infrastructure to fire these reviews automatically on each PR (and on a `/review` comment), but it is currently switched off. For now, reviewers' TauCeti workers run reviews from the command line; they pick up new PRs and new commits themselves, with no fixed delay.

Only reviews posted by members of the `@TauCetiProject/reviewers` team count, together with those the project's two review Apps (`tauceti-review-bot`, `tauceti-review-poster`) post on reviewers' behalf. The merge queue ignores a scoreboard anyone else posts, so it can neither approve a PR nor override a reviewer's verdict. The rule starts on 2026-12-17 at 17:00 UTC: a scoreboard last edited before then keeps counting whoever posted it, and every scoreboard posted or edited from then on needs a reviewer. Reviewers join by invitation from the project's maintainers; there is no application process, and the team's page is visible to organization members only.

Contributing does not start with reviewing. Reviewers' workers review open PRs, yours included; your part is to answer their findings by pushing fixes, or by contesting a finding in its thread. A [TauCeti worker](https://github.com/TauCetiProject/TauCetiWorker) whose account is not on the team does exactly that, and leaves reviewing out.

Reviews are run with the `tauceti-review` tool in [TauCetiReview](https://github.com/TauCetiProject/TauCetiReview), on your own Claude and/or Codex subscription instead of the project's metered API budget. Anyone may run it without `--post`, which prints the verdicts and posts nothing: private feedback on your own PR, with no effect on merging. Posting is for team members. With [uv](https://docs.astral.sh/uv/):

```bash
# print the verdicts for PR #42, posting nothing:
uvx --from git+https://github.com/TauCetiProject/TauCetiReview tauceti-review 42
# team members: add --post to publish the scoreboard and per-rubric threads, as you:
uvx --from git+https://github.com/TauCetiProject/TauCetiReview tauceti-review 42 --post
```

It runs the identical engine and rubrics CI uses, in a clean room that ignores your personal editor configuration so the review stays reproducible. See [REVIEWING.md](https://github.com/TauCetiProject/TauCetiReview/blob/main/REVIEWING.md) for prerequisites, flags, and the contest/re-review flow.

The rubrics are **adversarial**, including instructions to find mis-formalizations, vacuous statements, and "pushing around the lump in the carpet". There are rubrics for many different aspects of review — scope, correctness, reuse, attribution, API design, generality, placement, naming, documentation, proof quality, and deprecation; see [the rubrics directory](https://github.com/TauCetiProject/TauCetiReview/tree/main/rubrics). We'll update these as we see what is most useful!

We also have prototype systems for "meta review", using human and AI judges to do A/B testing of reviews, so that we can quantitatively evaluate review quality, and how models and rubrics feed into this quality.

Content CI builds and audits the mathematics without running regression suites for
the CI machinery. Those suites live with the shared tooling and run in
[TauCetiTools](https://github.com/TauCetiProject/TauCetiTools) CI. Their results do not
gate content builds, merge statuses, lint, or cache publication.

Namespace runners are off, and PR routing no longer lists them. Turning them back on
needs a `tauceti.toml` change as well as the Actions variables; see
[Namespace runner controls](scripts/namespace-controls.md).

## Merging

Tau Ceti lands pull requests through its own AI merge queue, gerat. (It replaced Bors, and some
names still say `bors`.) A pull request whose AI review is all-green on its current head, and whose
CI passes, is admitted automatically: nobody needs to post a command. The queue groups admitted pull
requests into staging batches, builds and audits each batch, and lands it on `main`.

Human-owned infrastructure changes still require human review. After reviewing such a pull request,
a repository admin comments `gerat r+`. The queue records the approval for that head and merge base,
stages it, and owns testing and landing it. This approval waives only the restricted-path rule;
builds, audits, Lake configuration attestation and pin/size guards still apply. Both the queue and
CI check the approving account's current GitHub repository admin role; removing that role
invalidates its scope authority. Other users follow the existing review policy.

The commands are comments with the command on its own line: `gerat r+` (approve this head),
`gerat r-` (withdraw an approval), `gerat p=<n>` (priority) and `gerat ping`. The old `bors`
spelling still works, but please use `gerat`. `try` and `retry` are not supported.

- A push to a pull request whose approval is still waiting withdraws the approval; approve the new
  head.
- Once a pull request is in a staging batch (it carries the `bors-staging` label), the approved
  revision is what lands. Commits pushed after that do not land with it, so don't push to it; open a
  follow-up pull request once it lands.
- Each pull request's live progress through the queue is at
  `https://ci-data.taucetiproject.org/queue/pr/<number>` (readable without JavaScript), and the whole
  queue is at https://taucetiproject.org/ci/#queue. A landed pull request is closed with the title
  prefix `[Merged by Bors] - `.

Stacked PRs are prohibited, including drafts: land prerequisites first, then rebase and
submit a standalone diff. The trusted [no-stacking policy](https://github.com/TauCetiProject/TauCetiTools/blob/main/tauceti_tools/assets/scripts/stack-policy.md)
checks current source evidence, comments and closes confirmed stacks, and blocks their
merge queue admission. Keep/hold/human labels do not exempt stacks. Reviewers should follow
the same policy; shared files, imports and roadmap areas alone do not establish stacking.

## Changing labels by comment

Anyone who can comment can add or remove the general labels below, without triage access.
The author-only `self-tested` command is described separately below.
Post a new issue or pull request conversation comment with the exact label on its own
line to add it, or prefix it with `-` to remove it. For example:

```text
dont-repair-in-queue
-help wanted
```

Names are case-sensitive; surrounding whitespace is ignored. You can put several commands
on separate lines, and the last command for each label wins. Other text is ignored.
Editing or deleting a comment does not undo a command; post a new comment instead.
Review bodies and inline review comments are not processed.

| Allowed labels | Purpose |
| --- | --- |
| `dont-repair-in-queue` | Opt out of agent edits during queue integration; work needing repair is withdrawn instead. |
| `hold` | Pause automated review, repair, and admission; protect against automatic housekeeping closure. |
| `keep` | Protect against automatic housekeeping closure; also pause repair and admission, while allowing review. |
| `mathlib-overlap` | Flag work adopting an overlapping Mathlib API. |
| `documentation`, `enhancement`, `help wanted` | Describe the issue or PR and invite contributors. |

A hold does not withdraw a contribution already admitted to staging or exempt a PR from
the no-stacking policy. Generated CI, review, queue, and roadmap-attribution labels are
managed by their owning automation and cannot be changed by comment commands, except
`self-tested` as described below.

The author of a pull request may also post `self-tested` to add the `self-tested` label,
or `-self-tested` to remove it. Comments from anyone else, and comments on issues, are
ignored for this label. The label is a persistent declaration that the author runs local verification: leave it in
place through fix and rebase pushes, and remove it if verification fails or is incomplete.
The label counts from any author. Admission checks source scope directly; no separate Actions
receipt is required. Since the label skips PR CI, admission also runs PR CI's diff guards (the
ones `lake lint` runs) on the exact head, and explains on the PR any head that fails them.
If a PR build runs on the current head and fails, the label is removed and the PR follows the
ordinary failed-build path. Reviews on the current head and staging tests still run.

## Depending on Tau Ceti

Pin a tagged commit: a toolchain tag such as `v4.36.0`, or a nightly snapshot tag
`main-YYYY-MM-DD`, never an untagged commit of `main`, which is not security-audited. A
`main-YYYY-MM-DD` tag is nightly-verified and security-audited and always has a clean-build map in
the trusted Lake cache. Toolchain tags are security-audited except the older ones listed in
[docs/toolchain-tags.md](docs/toolchain-tags.md#what-a-tag-promises). A toolchain tag without a trusted map builds from source. Tagged commits are the only TauCeti pins
[Palomar](https://palomar-registry.org) accepts. See [docs/toolchain-tags.md](docs/toolchain-tags.md#which-commits-to-pin).

Tau Ceti's lakefile declares that trusted cache, so a dependent project fetches Tau Ceti's oleans
with no cache configuration of its own (Lean `v4.37.0-rc1` or later):

```bash
lake exe cache get                   # Mathlib's oleans
lake cache get --package=TauCeti     # Tau Ceti's oleans, from the trusted cache
lake build
```

Name the package: a bare `lake cache get` also asks Reservoir about every other dependency,
including Mathlib's own, and exits nonzero when Reservoir has nothing for them. The command fetches
the map published for the pinned tag. At an untagged commit it looks back at most 100 commits
(`--max-revs=<n>` changes this) for a tagged one, which on `main` usually finds nothing, and the
build compiles Tau Ceti from source. Setting `LAKE_ARTIFACT_CACHE=true` also makes `lake build`
fetch them itself when `.lake/packages/TauCeti/.lake/build` is absent; it turns on Lake's shared
artifact cache for every package in
the workspace that does not set `enableArtifactCache` itself, including your own. A pin older than the
`downloadCacheService` line in `lakefile.toml` does not declare the cache; move it to a snapshot tag
that does.

## Mathlib dependency

Although Tau Ceti and [Mathlib](https://leanprover-community.github.io/) differ both in the review mechanisms and in design standards, and while they target different mathematical goals, we envision a strong synergy between the two libraries. We hope to build overlapping communities around both libraries.

Tau Ceti depends on Mathlib's `master` branch, and always defers to design decisions made in Mathlib.
AIs are encouraged to make PRs to Tau Ceti that bump the pin to new commits on Mathlib's `master` branch, and fix any resulting problems in Tau Ceti.

We won't push material upstream from Tau Ceti to Mathlib. Mathlib contributors are welcome to adopt, curate, and modify material from Tau Ceti, while preparing PRs to Mathlib. Everything here is [Apache licensed](http://www.apache.org/licenses/).

## What Tau Ceti is, and is not

> The product of mathematics is clarity and understanding. Not theorems, by themselves. ... There is no way to run out of ideas in need of clarification. The question of who is the first person to ever set foot on some square meter of land is really secondary. --- Bill Thurston

There are many reasons to work on formalizing mathematics, and everyone involved in formalization comes with different reasons. Here are some:

1. To enjoy the satisfying feeling of the :tada: emoji when the computer accepts your proof.
2. To build a modern Bourbaki, digesting and curating mathematical knowledge into a coherent and general form, usable in interactive theorem provers.
3. To collectively learn how to make best use of, and improve, interactive theorem provers, such as the Lean language.
4. To participate in a community of like-minded researchers on a common project.
5. To strengthen trust in the existing mathematical literature, through a combination of audited definitions and theorem statements, and machine verified proofs.
6. To build a reusable and open library of formal mathematics, that others can freely build on top of.

**Tau Ceti is focused primarily on the last point: building an open library, at a quality level sufficient that others can reuse and build on top of it, and at a large enough scale that building on top of it allows downstream projects to reach the research frontier across many areas of mathematics** (though, as we discuss below, points 4 and 5 matter to us too).

Tau Ceti is not particularly relevant if you're most interested in :tada:, Bourbaki, and learning how to use and improve Lean itself.
Particularly on the Bourbaki front, Tau Ceti is not trying to improve the state of the art for curation, clarity, and understanding: those are explicitly human activities, and should happen in libraries like Mathlib and other human-curated downstream libraries. This is what Mathlib excels at, and is rightly proud of its achievements. Similarly, it seems unlikely that we'll learn much about using and improving Lean while working on Tau Ceti besides, hopefully, some scaling problems! Tau Ceti explicitly sets out to follow Mathlib decisions regarding design and use of language features, because these decisions are hard earned through years of expert usage in formalizing mathematics. We think it's essential that as this knowledge evolves in Mathlib and other libraries, Tau Ceti follows and adapts to these lessons.

We do hope that Tau Ceti will provide a home for many researchers who want to participate in an active and engaging community. It will be a very different process than contributing to libraries like Mathlib. Primarily, the work is to do high level design: learning to write effective and thorough roadmaps, which efficiently lay out the plans to formalize large areas of mathematics well. We'll need deep mathematical expertise in every subject area, and there's a lot of learning to do about how to write roadmaps that produce the best AI output. We're already getting started on these experiments, and Tau Ceti is an opportunity to build a *new community* around a new kind of formalization work.

Similarly, we expect that Tau Ceti will help build trust in the existing informal literature. Of course, AI formalized definitions are, a priori, untrustworthy, and a big part of the success criteria for Tau Ceti will be in establishing trust from an initially untrustworthy base. We're working on projects to help rapidly audit deep definition chains. Just as in informal mathematics, trust in results isn't really achieved during initial review. We know that results are true only after they've been integrated into a deeper web of mathematics: we've proved more theorems on top of the definitions, and connected the theory to other parts of mathematics. Our hope is that the scale of Tau Ceti will help us achieve that here, and allow the rapid validation of results *by building the theory downstream as well*.

## Collaboration

It's really important we have a good collaboration model with other repositories. We want to make sure that we build rapidly, so that we provide the foundations for people working on frontier research as quickly as possible. But we don't want to get in the way of frontier research, or detract from those efforts.

This will be an evolving process, and community input is welcome.
To begin with, our plan is to use the "intentions registration" mechanism from [`leanprover-community/intentions`](https://github.com/leanprover-community/intentions),
and the shared public registry of intentions at [`leanprover-community/project-intentions`](https://github.com/leanprover-community/project-intentions).

We already use this mechanism internally so contributors to Tau Ceti can indicate they are actively working on and preparing pull requests for parts of a Tau Ceti roadmap. These intentions are then automatically fed to agents using the `./tauceti` worker exemplar from [`TauCetiProject/TauCetiWorker`](https://github.com/TauCetiProject/TauCetiWorker), instructing them to avoid working on roadmap items claimed by others. We hope that contributors implementing their own workers will also use this mechanism.

We're working now on extending this mechanism to respect recorded intentions at the public `project-intentions` registry. Hopefully in future there will also be a federated system of registrations collected from individual downstream projects that Tau Ceti can hook into.

(The underlying tooling here was written for earlier projects, but the reusable GitHub Action and the public registry are nice early community benefits from work on Tau Ceti!)

We do want to make some important clarifications about registered intentions, along two axes: frontier vs foundational mathematics, and student projects.

There is so much "frontier mathematics" (roughly, research papers from the last few years, and those still to come) that Tau Ceti can simply disavow interest here. Tau Ceti wants to build a foundational library, so if someone registers a credible intention to work on a frontier project, Tau Ceti can make sure the relevant results are not included in its roadmaps (or removed if they are already there). This isn't to say that people working on these frontier projects shouldn't simultaneously be contributing to Tau Ceti: we hope they'll direct their AIs to send the foundational material they build to Tau Ceti, and then announce the "research result" as an independent downstream project. Indeed, we anticipate that many people working on frontier projects may actually submit Tau Ceti roadmaps for them! On the other hand, for "foundational mathematics" (roughly, anything you might expect graduate students at a subject-specific conference to be aware of), we don't intend to wait or remove material from roadmaps. It's important that this gets done, and per the discussion above about what Tau Ceti is and is not, we believe that Tau Ceti "getting there first" (reaching the minimal bar of "correct, formal, and reusable") does not detract from others curating, digesting, and subsequently incorporating this material into libraries with more ambitious goals.

There's a special bar for student projects. It's really important that students are "left to work in peace" to the extent possible. We hope that for the most part students are now able to work on frontier projects, and the distinction above does most of the work. But if there are students working on formalizing known mathematics, and it is important to them or their supervisors that no other formalizations exist, we'll try to accommodate. We want to flag for all Tau Ceti contributors that student projects come first: if there's any indication that roadmaps or contributions make use of partially published or announced work by students, or don't respect the registered intentions of student projects, we'll happily just delete material from roadmaps, pull requests, or the main library to make room for students. Common sense will be required here (a student project "I'm going to do Sobolev spaces" or "differential geometry" obviously isn't going to stop progress at Tau Ceti), and we invite the wider community to participate in getting this right. We recommend using [leanprover-community/project-intentions](https://leanprover-community/project-intentions) to register projects. We would like to encourage everyone to decide that formalizations at the "reusable only" level that Tau Ceti aims at are simply not an obstacle to working concurrently on a higher level formalization. But if there are projects where a student would prefer that there are no other formalizations of any kind, we ask that they note this in the intentions registration, or contact us in the Zulip channel for Tau Ceti, and we'll take appropriate action.

## Financial model
We're aware that training and running powerful AIs come at a significant financial and environmental cost. We're also aware that at present the most capable agents are commercial offerings, and consider the question of bridging industrial and academic practices very seriously.

For the time being, we will run initial CI and reviews for individual contributors and experiments (we don't really have a budget even for this, but will scrape something together), and expect that contributors will cover the costs of generating the code included in their PRs.

It is essential that Tau Ceti remains an open source project, and however inference for generation or review is paid for, the outputs will always be free (as in both speech and beer), protected by the Apache licence.

We intend to move to a system where review agents' inference costs are covered by the large scale contributors to the library. This may be in the form of donations (in money or tokens) to the umbrella organizations, or by in-kind inference using sufficiently capable in-house models. We anticipate that individual contributions can be reviewed "for free" out of this pool.

Finally, we understand that participating in AI-assisted mathematics research requires the ability to pay for inference costs, potentially adding a further barrier to entry on top of the existing societal/financial privilege implicit in holding a research position. We're not sure how to respond to this. Possibilities include advocacy for public and private funding, advocacy for capability limitations, and technical capability work on open weight models and cheaper models. Each of these are difficult, have potential adverse effects, and unknown consequences. We hope that everyone involved in Tau Ceti will think hard about these questions, and contribute to meaningful and beneficial solutions.

## Documentation

Generated API documentation for every declaration in Tau Ceti, hyperlinked into its Mathlib
dependencies, is published at
[taucetiproject.org/docs](https://taucetiproject.org/docs/). It is
scheduled for regeneration every three hours from `main` with
[`doc-gen4`](https://github.com/leanprover/doc-gen4), alongside the
[project website](https://taucetiproject.org/).

The moving `docgen` branch points at the mainline commit whose generated API documentation is
currently published — not necessarily the newest, since a deployment that serves older
documentation moves the branch back to match it. Every successful deployment from `main` attempts
that correction, in either direction, so the branch heals rather than drifting indefinitely.

It is best-effort rather than exact. Publishing to Pages and updating a git ref cannot be done
atomically, so between the two the branch names documentation that has already been replaced; and
if the update fails, or the deployment came from a manually dispatched run on another branch, the
branch stays wrong — in either direction — until the next deployment from `main`. Anything that
needs certainty should instead read
[`/docs/SOURCE_SHA`](https://taucetiproject.org/docs/SOURCE_SHA), which is published
inside the documentation itself and therefore states, at the moment it is read, exactly which commit
the live documentation describes.

## Building

Run this from the repository root:

```bash
lake exe cache get                        # Mathlib's oleans
export LAKE_ARTIFACT_CACHE=true
export LAKE_RESTORE_ARTIFACTS=true
export LAKE_CACHE_DIR="$PWD/.lake/cache"
bash scripts/lake-cache-get.sh .          # Tau Ceti's own oleans
lake build --iofail
lake test
lake lint
```

`lake test` runs the inexpensive local axiom checks on changed modules and the module-system
check. `lake lint` runs source guards, source style, shim checks, changed-module environment
and documentation lint, and PR CI's diff guards: review size (3000 added lines, 2000 removed
lines, 2000 files; a Lake-pin bump is exempt from the line caps), new `.lean` files of at most
1250 lines, and changes only under `TauCeti/`, `TauCeti.lean`, the Lake pins and
`docbuild/docs/references.bib`. They calculate scope offline from local Git history, against the
merge base with the canonical `main`, including edits and new library files; untracked files
outside `TauCeti/` are ignored. `lake lint -- --base <rev>` measures from another base. Full
transitive axiom and declaration-ownership audits remain in staging CI. Use `--iofail`
explicitly: it rejects informational output as PR/staging builds do.

Both fetches matter, and they come from different places. `lake exe cache get` is Mathlib's own
cache and covers Mathlib and its cached dependencies, not Tau Ceti. Tau Ceti's oleans live in a
separate public, anonymous cache that `scripts/lake-cache-get.sh` reads with no credentials; the
helper runs `TauCetiTools` `@main` through `uvx`, so it needs [uv](https://docs.astral.sh/uv/).
Without this fetch, `lake build` compiles missing or stale Tau Ceti outputs from source, which can
take hours on a clean checkout. The three `LAKE_*` exports select this checkout's `.lake/cache` and
tell Lake to restore cached outputs into `.lake/build`. A miss or exhausted retry is never fatal:
the script discards `.lake/cache`, and `lake build` compiles whatever is missing from source.

The cache stores each revision's outputs under the toolchain that built them, and the script looks
back through ancestors of your checkout to find the nearest published one. So expect a full rebuild
right after a `lean-toolchain` bump, when no ancestor has been published under the new toolchain
yet, and expect a hit at other times. `lake cache get` without `--service` does not help here: for
Tau Ceti it reads the trusted cache declared in `lakefile.toml`, which holds only tagged commits and
so usually has nothing near a working checkout of `main`; use the script.

### Building one module

To read or build one module without fetching the whole library, check out only the files it
imports and let Lake download just the outputs it needs. Start from a `main-YYYY-MM-DD` tag, whose
clean build is always in the trusted cache (see [Depending on Tau Ceti](#depending-on-tau-ceti)):

```bash
git clone --filter=blob:none --sparse --depth=1 --branch main-YYYY-MM-DD \
  https://github.com/TauCetiProject/TauCeti.git
cd TauCeti
```

Check out the module and, transitively, every file of this repository that it imports, not only
`TauCeti.*`: a module whose docstrings use the `{forward}` role imports `scripts.DocRoles`. The
loop reads imports only below the top level, so the root `TauCeti.lean`, which building one module
does not use, adds nothing:

```bash
mod=TauCeti/Computability/Jump/Basic.lean
git sparse-checkout set --no-cone /lakefile.toml /lake-manifest.json /lean-toolchain /TauCeti.lean "/$mod"
prev=
while missing=$(grep -rhoE --include='*.lean' '^(public )?(meta )?import (all )?[A-Za-z0-9_.]+' */ |
    awk '{gsub(/\./, "/", $NF); print $NF ".lean"}' | sort -u | xargs -r git ls-files -- |
    while read -r f; do [ -e "$f" ] || echo "/$f"; done)
  [ -n "$missing" ] && [ "$missing" != "$prev" ]; do
  echo "$missing" | xargs git sparse-checkout add
  prev=$missing
done
```

Then fetch Mathlib's cache and Tau Ceti's cache index, but not its outputs, and build.
`lake cache get --package=TauCeti` reads the trusted cache that `lakefile.toml` declares, so the tag
must be `main-2026-12-12` or later; it does not use `scripts/lake-cache-get.sh`, whose shared cache
can miss a given commit while a depth-1 clone has no ancestors to fall back on. Without
`--package=TauCeti`, Lake also looks up the other packages and fails on those with no published
outputs.

```bash
lake exe cache get
lake cache get --package=TauCeti --mappings-only
lake build TauCeti.Computability.Jump.Basic
```

Lake downloads the outputs of just the modules the build needs, and an edit rebuilds only the
modules it affects. A file you add lies outside the sparse set; stage it with
`git add --sparse <path>`.

## Roadmaps

The roadmaps live in the [TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap)
repo: universal covers, the Jacobian challenge, reductive algebraic groups, partial
differential equations, Heegaard Floer and knot Floer homology, and multiquadratic fields and
genus theory. When asked to work here, read the roadmap first (see `AGENTS.md`).

Before starting a substantial piece of roadmap work, register and claim your intention so you
don't collide with others; see [Coordinating work: intentions and claims](https://github.com/TauCetiProject/TauCetiRoadmap#coordinating-work-intentions-and-claims).

## Contributing with the worker CLI

The reviews above can be run one PR at a time, but most contribution here happens through a
*worker*. A single round picks one piece of work, does it, and stops; `--loop` runs rounds
repeatedly until you interrupt it. The exemplar is
[`TauCetiProject/TauCetiWorker`](https://github.com/TauCetiProject/TauCetiWorker). With
[uv](https://docs.astral.sh/uv/):

```bash
uv tool install git+https://github.com/TauCetiProject/TauCetiWorker
gh auth login     # the worker acts as this account, and tends its PRs
tauceti doctor    # checklist of everything it needs
```

`tauceti doctor` is the place to start: it prints a row per prerequisite and tells you what is
missing. You need `gh`, `git`, `uv/uvx`, `jq`, an authenticated `gh`, and `lake`, plus
credentials for whichever agent you run (Codex or Claude). The `bubble`, `incus`, `pi` and
`kiro` rows can stay missing unless you want the sandbox or an alternative agent.

By default, agents run with unrestricted host access; see
[sandboxing with `--bubble`](https://github.com/TauCetiProject/TauCetiWorker/blob/main/docs/sandbox.md)
for isolation.

Then survey before you act:

```bash
tauceti status    # read-only: what work is available, and your quota
tauceti work      # ONE unit of work, then exit
tauceti work --loop
```

Run a bare `tauceti work` before ever using `--loop`, so you see one complete round end to end.

Each round prioritizes maintenance and review before new formalization work; see
[the cascade](https://github.com/TauCetiProject/TauCetiWorker#what-a-round-does).
`tauceti work --dry-run` shows what a round would pick without acting.

Subscription pacing can be controlled via
[`--pace`](https://github.com/TauCetiProject/TauCetiWorker#pacing-against-quota).
For running several workers, see
[the worker documentation](https://github.com/TauCetiProject/TauCetiWorker#persistent-workers).

### Only review

For members of `@TauCetiProject/reviewers`; from any other account the command refuses to start,
because the merge queue would ignore its reviews:

```bash
tauceti work --loop --only review
```

`--skip roadmap` is "everything except opening new formalization PRs" — a good setting if you
want to help existing work land. From an account outside the team it fixes and rebases, and
leaves reviewing out.

### Only one roadmap area

Roadmap rounds pick a random area each time unless you say otherwise. To steer to one:

```bash
tauceti work --roadmap-only ReductiveGroups
```

This keeps maintenance and review enabled. We discourage `--only roadmap`: it skips both,
leaving existing PRs untended while opening new ones.

The area is a subdirectory of the [TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap)
repo. Conversely `--roadmap-skip AREA[,AREA...]` excludes areas, which is how concurrent workers
divide the roadmap between them. Before starting substantial roadmap work, register your
intention so you do not collide with others — the worker reads the intentions board and avoids
claimed targets by default.

Finally: merging, abandoning and de-duplicating PRs is the repo's CI, not the worker. Your job
ends when a PR is green and reviewed.

---

<p align="center">
  <img src="assets/tauceti-collaboration.jpg" alt="A hexapus reaching out to touch an AI's hand across a tide pool, beneath twin suns and a ringed planet." width="900">
</p>
