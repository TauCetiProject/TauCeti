/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.Idempotent

/-!
# Idempotent polynomials

An idempotent of `R[X]` that vanishes at a point of `R` is zero. The coefficient ring is an
arbitrary commutative ring. Geometrically, an open and closed subset of the affine line over `R` is
the preimage of a subset of `Spec R`, so it is empty if it does not meet a given section.

## Main results

* `Polynomial.eq_zero_of_isIdempotentElem_of_eval_eq_zero`: an idempotent polynomial with a zero in
  `R` is zero.
* `Polynomial.eq_one_of_isIdempotentElem_of_eval_eq_one`: an idempotent polynomial with the value
  one at a point of `R` is one.

## See also

* `TauCeti.Algebra.Polynomial.Laurent.Idempotent`: the same for Laurent polynomials and units.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- An idempotent polynomial with a zero in `R` is zero. -/
theorem eq_zero_of_isIdempotentElem_of_eval_eq_zero {p : R[X]} (hp : IsIdempotentElem p)
    {r : R} (h : p.eval r = 0) : p = 0 := by
  by_contra h0
  obtain ⟨n, hn⟩ := finiteMultiplicity_X_sub_C r h0
  rw [← hp.pow_succ_eq n] at hn
  exact hn (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr h) _)

/-- An idempotent polynomial with the value one at some point of `R` is one. -/
theorem eq_one_of_isIdempotentElem_of_eval_eq_one {p : R[X]} (hp : IsIdempotentElem p)
    {r : R} (h : p.eval r = 1) : p = 1 :=
  (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_eval_eq_zero hp.one_sub (r := r)
    (by simp [h]))).symm

end Polynomial
