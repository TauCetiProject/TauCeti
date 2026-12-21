/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import TauCeti.Algebra.Polynomial.LinearFactor.Basic

/-! # Signs of trailing coefficients of products of linear factors

For the product of linear factors `X - a` over a multiset of elements of an ordered ring, the
lowest nonzero coefficient has the sign `(-1) ^ m`, with `m` the number of positive `a`.
This is the sign bookkeeping behind the parity part of Descartes' rule of signs over a
real closed field.

## References

S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
Section 2.2.1.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The lowest nonzero coefficient of `∏ (X - a)` over a multiset of elements of an ordered ring
has the sign `(-1) ^ m`, where `m` is the number of positive elements, counted with
multiplicity. -/
theorem sign_trailingCoeff_multiset_prod_X_sub_C (s : Multiset R) :
    SignType.sign (s.map fun a => X - C a).prod.trailingCoeff = (-1) ^ s.countP (0 < ·) := by
  induction s using Multiset.induction_on with
  | empty => simp [trailingCoeff_eq_coeff_zero]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, trailingCoeff_mul, sign_mul, ih,
      Multiset.countP_cons]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · simp [trailingCoeff_X_sub_C ha.ne, ha.not_gt, sign_pos (neg_pos.mpr ha)]
    · rw [C_0, sub_zero, ← pow_one X, trailingCoeff_X_pow]
      simp
    · simp [trailingCoeff_X_sub_C ha.ne', ha, sign_neg (neg_neg_iff_pos.mpr ha), pow_succ]

end Polynomial
