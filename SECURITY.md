# Security

## Depending on Tau Ceti

`main` is not security-audited: a commit can land there before anyone has checked it for
code that does harm when the library is built or imported. Do not depend on an untagged
commit of `main`. Depend only on one of these tags:

- **A nightly snapshot tag `main-YYYY-MM-DD`.** Its commit is both
  - *nightly-verified*: the nightly run created on that UTC date built it, then the head of
    `main`, from source with no cached Tau Ceti output, passed its build audits and published
    that build to the trusted Lake cache channel; and
  - *security-audited*: it lies on `main`'s first-parent history at or behind the protected
    `security-audit` cursor.

  The security-audit GitHub App creates these tags. They are annotated, name the nightly run
  and the cursor commit, and are never moved or deleted. A day with no new verified commit
  has no tag, and a tag may appear days after its date if the audit lags.
- **A toolchain tag `vX`**, such as `v4.36.0`, when you want a Lean release. New toolchain
  tags on `main` must lie on its first-parent history at or behind the `security-audit`
  cursor, and toolchain tags are never moved or deleted. Two tags are not covered by the
  audit: `v4.33.0`, made before the audit existed, and the maintenance release
  `v4.35.0+patch1`, made on a branch off `main`.

[docs/toolchain-tags.md](docs/toolchain-tags.md#which-commits-to-pin) has the details and how
to find the newest snapshot.

## What the audit covers

The audit inspects every commit, in order, to `TauCeti/` and `TauCeti.lean` for IO, executable
metaprogramming beyond macros and notation, unsafe or foreign code and executable
initialization. The inspection is by language models; a finding or any doubt stops the
cursor until a human reviews it. It does not cover Mathlib or other dependencies, workflows,
scripts or other infrastructure, and it does not judge whether proofs are correct (the Lean
kernel does that). See [docs/security-audit.md](docs/security-audit.md).

## Running a worker

A TauCetiWorker builds unreviewed pull requests. Run it in a sandbox, VM or disposable
machine, for example with its
[`--bubble` sandbox](https://github.com/TauCetiProject/TauCetiWorker/blob/main/docs/sandbox.md).

## Reporting a problem

Report a suspected security problem privately, by direct message to a Tau Ceti maintainer on
the [Lean Zulip](https://leanprover.zulipchat.com), rather than in a public issue or pull
request.
