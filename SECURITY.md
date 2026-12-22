# Security

## Depending on Tau Ceti

`main` is not security-audited: a commit can land there before anyone has checked it for
code that does harm when the library is built or imported. Do not depend on an untagged
commit of `main`. Depend only on one of these tags:

- **A nightly snapshot tag `main-YYYY-MM-DD`.** Its commit is both
  - *nightly-verified*: a nightly verification run on `main` created on that UTC date built
    it, then the head of `main`, from source with no cached Tau Ceti output, passed its build audits and published
    that build to the trusted Lake cache channel; and
  - *security-audited*: it lies on `main`'s first-parent history at or behind the protected
    `security-audit` cursor.

  The security-audit GitHub App creates these tags. They are annotated, name the nightly run
  and the cursor commit, and are never moved or deleted. A day with no new verified commit
  has no tag, and a tag may appear days after its date if the audit lags (a nightly the audit
  has not reached within 30 days is never tagged).
- **A toolchain tag `vX`**, such as `v4.36.0`, when you want a Lean release. Toolchain tags
  are never moved or deleted, and new ones must lie on `main`'s first-parent history at or
  behind the `security-audit` cursor. Of the existing tags, `v4.35.0` and later are covered
  this way, except the maintenance release `v4.35.0+patch1`, made on a branch off `main`.
  `v4.33.0` is also off `main`, and `v4.33.0-rc1` to `v4.35.0-rc3` predate the audit (see
  below).

[docs/toolchain-tags.md](docs/toolchain-tags.md#which-commits-to-pin) has the details and how
to find the newest snapshot.

## What the audit covers

The audit inspects `TauCeti/` and `TauCeti.lean` for IO and executable metaprogramming beyond
macros and notation. Every commit after the bootstrap `8eecb48e` (12 October 2026) is inspected
in order, in batches, by language models; history up to the bootstrap had a single static
source audit of that snapshot. A finding or any doubt stops the cursor until an administrator
reviews the code and either fixes it or attests the range by hand. The audit does not cover
Mathlib or other dependencies, workflows, scripts or other infrastructure, and it does not
judge whether proofs are correct. It is a bounded source inspection, not a certification of
safety: a model can miss obfuscated code. See [docs/security-audit.md](docs/security-audit.md).

## Running a worker

A TauCetiWorker builds unreviewed pull requests. Run it in a sandbox, VM or disposable
machine, for example with its
[`--bubble` sandbox](https://github.com/TauCetiProject/TauCetiWorker/blob/main/docs/sandbox.md).

## Reporting a problem

Report a suspected security problem privately, rather than in a public issue or pull request:
send a direct message on the [Lean Zulip](https://leanprover.zulipchat.com) to a member of the
[TauCetiProject organization](https://github.com/orgs/TauCetiProject/people). If you can't tell
whom to contact, ask in the Lean Zulip's Tau Ceti channel, without details, and someone will
reply privately.
