/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Monoid

/-!
# Powers in a monoid by repeated squaring

Mathlib's `npowBinRec` computes a natural power by repeated squaring, and `npowRec_eq_npowBinRec`
compares it with the linear recursion `npowRec`. The power operation of a monoid is a field of the
structure, which need not be defined by either recursion. This file shows that it agrees with
`npowBinRec`, so that a power can be rewritten into a form which evaluates with few
multiplications.

## Main results

* `TauCeti.pow_eq_npowBinRec`: in a monoid, `x ^ n = npowBinRec n x`.
-/

public section

namespace TauCeti

/-- In a monoid, natural powers agree with the powers `npowBinRec` computed by repeated
squaring. -/
@[to_additive /-- In an additive monoid, natural multiples agree with the
multiples `nsmulBinRec` computed by repeated doubling. -/]
theorem pow_eq_npowBinRec {M : Type*} [Monoid M] (x : M) (n : ℕ) : x ^ n = npowBinRec n x := by
  induction n with
  | zero => rw [pow_zero, npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

end TauCeti
