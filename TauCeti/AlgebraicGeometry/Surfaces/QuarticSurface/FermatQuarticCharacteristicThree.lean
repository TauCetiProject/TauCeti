/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# The Fermat quartic in characteristic three

The Fermat quartic is the power sum `MvPolynomial.psum (Fin 4) R 4`, which is
homogeneous of degree four by `TauCeti.isHomogeneous_psum`. Using
`TauCeti.pderiv_psum`, we show that in characteristic three the evaluated partial
derivatives of the quartic power sum are the coordinate cubes for any finite variable
type. Over a reduced coefficient semiring, they do not vanish simultaneously at a nonzero
vector. Taking the variable type to be `Fin 4` gives the Fermat quartic case.
-/

public section

open MvPolynomial

namespace TauCeti

/-- In characteristic three, the `i`-th partial derivative of the quartic power sum
evaluates to `v i ^ 3`. -/
@[simp↓]
theorem eval_pderiv_psum_four_of_char_three {σ R : Type*} [Fintype σ]
    [CommSemiring R] [CharP R 3] (v : σ → R) (i : σ) :
    eval v (pderiv i (psum σ R 4)) = v i ^ 3 := by
  have h4 : ((4 : ℕ) : R) = 1 := by
    rw [Nat.cast_succ, CharP.cast_eq_zero R 3, zero_add]
  simp only [pderiv_psum, map_mul, map_natCast, map_pow, eval_X, Nat.reduceSub, h4, one_mul]

/-- Over a reduced commutative semiring of characteristic three, a nonzero coordinate
vector has a nonzero evaluated partial derivative of the quartic power sum. -/
theorem exists_eval_pderiv_psum_four_ne_zero_of_char_three {σ R : Type*} [Fintype σ]
    [CommSemiring R] [CharP R 3] [IsReduced R] {v : σ → R} (hv : v ≠ 0) :
    ∃ i, eval v (pderiv i (psum σ R 4)) ≠ 0 := by
  by_contra! h
  apply hv
  funext i
  have hcube : v i ^ 3 = 0 := by
    simpa only [eval_pderiv_psum_four_of_char_three] using h i
  exact IsNilpotent.eq_zero ⟨3, hcube⟩

end TauCeti
