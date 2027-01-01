/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Idempotent

/-!
# Idempotent polynomials

Over any semiring, an idempotent polynomial with vanishing constant coefficient is zero.
Polynomials adding to one commute whenever their constant coefficients commute. These two
facts allow one to study decompositions of the unit by scaling algebra generators.

Over a commutative semiring `R`, Taylor shift turns evaluation at any point into the
constant coefficient. Thus an idempotent of `R[X]` that vanishes at a point of `R` is zero.
For a commutative ring this has a geometric interpretation. An open and closed subset
of the affine line over `R` is the preimage of a subset of `Spec R`, so it is empty
if it does not meet a given section.

## Main results

* `Polynomial.eq_zero_of_isIdempotentElem_of_coeff_zero_eq_zero` detects zero idempotents
  by the constant coefficient over any semiring.
* `Polynomial.commute_of_add_eq_one_of_commute_coeff_zero` reduces commutation to the
  constant coefficients for a decomposition of one.
* `Polynomial.eq_zero_of_isIdempotentElem_of_eval_eq_zero` detects zero over a commutative
  semiring by evaluation at a point.
* `Polynomial.eq_one_of_isIdempotentElem_of_eval_eq_one` detects one over a commutative
  ring by applying the zero test to the complementary idempotent.

## See also

* `TauCeti.Algebra.Polynomial.Laurent.Idempotent` tests vanishing of Laurent idempotents
  at a unit of a commutative ring.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] {p q : R[X]}

/-- An idempotent polynomial over a possibly noncommutative semiring is zero
if its constant coefficient vanishes. -/
theorem eq_zero_of_isIdempotentElem_of_coeff_zero_eq_zero (hp : IsIdempotentElem p)
    (h : p.coeff 0 = 0) : p = 0 := by
  by_contra hn
  have hd := natTrailingDegree_ne_zero.mpr ⟨hn, h⟩
  have hl := le_natTrailingDegree_mul (p := p) (q := p) (by rwa [hp.eq])
  rw [hp.eq] at hl
  omega

/-- Polynomials summing to one commute if their constant coefficients do, even when
addition in the coefficient semiring does not admit cancellation. -/
theorem commute_of_add_eq_one_of_commute_coeff_zero (h : p + q = 1)
    (hc : Commute (p.coeff 0) (q.coeff 0)) : Commute p q := by
  -- The positive-degree parts of the two products are additive inverses of the same term.
  have h₁ : divX (p * p + q) + divX (p * q) = 0 := by
    rw [← divX_add, add_right_comm, ← mul_add, h, mul_one, h, divX_one]
  have h₂ : divX (p * p + q) + divX (q * p) = 0 := by
    rw [← divX_add, add_right_comm, ← add_mul, h, one_mul, h, divX_one]
  have hd := neg_unique h₁ h₂
  have he : (p * q).coeff 0 = (q * p).coeff 0 := by simpa only [mul_coeff_zero] using hc.eq
  calc
    p * q = _ := (divX_mul_X_add _).symm
    _ = q * p := by rw [hd, he, divX_mul_X_add]

end Semiring

/-- An idempotent polynomial over a commutative semiring is zero if it vanishes at a point. -/
theorem eq_zero_of_isIdempotentElem_of_eval_eq_zero {R : Type*} [CommSemiring R]
    {p : R[X]} (hp : IsIdempotentElem p) {r : R} (h : p.eval r = 0) : p = 0 :=
  (taylor_eq_zero r p).mp (eq_zero_of_isIdempotentElem_of_coeff_zero_eq_zero
    (hp.map (taylorAlgHom r)) (by simpa using h))

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, an idempotent polynomial taking the value one at a point is one. -/
theorem eq_one_of_isIdempotentElem_of_eval_eq_one {p : R[X]} (hp : IsIdempotentElem p)
    {r : R} (h : p.eval r = 1) : p = 1 :=
  (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_eval_eq_zero hp.one_sub (r := r)
    (by simp [h]))).symm

end Polynomial
