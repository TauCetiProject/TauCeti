/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The Fermat quartic in characteristic three

The polynomial `fermatQuarticCharacteristicThreePolynomial` is the homogeneous sum of
the fourth powers of the four coordinate variables. Using the formal derivative
`MvPolynomial.pderiv`, we show that in characteristic three the evaluated partial
derivatives are the coordinate cubes. Over a reduced coefficient semiring, they do not
vanish simultaneously at a nonzero vector, as required by the projective Jacobian check.
-/

public section

open MvPolynomial
open scoped BigOperators

namespace TauCeti

/-- The Fermat quartic `∑ i : Fin 4, X i ^ 4`, over any commutative semiring. -/
noncomputable def fermatQuarticCharacteristicThreePolynomial (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 4) R :=
  ∑ i, X i ^ 4

/-- The Fermat quartic `fermatQuarticCharacteristicThreePolynomial R` is homogeneous of
degree `4`, independently of the characteristic of `R`. -/
theorem isHomogeneous_fermatQuarticCharacteristicThreePolynomial (R : Type*) [CommSemiring R] :
    (fermatQuarticCharacteristicThreePolynomial R).IsHomogeneous 4 := by
  rw [fermatQuarticCharacteristicThreePolynomial]
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X R i).pow 4

/-- The `i`-th formal partial derivative of the Fermat quartic is `4 * X i ^ 3`. -/
@[simp]
theorem fermatQuarticCharacteristicThreePolynomial_pderiv (R : Type*) [CommSemiring R]
    (i : Fin 4) :
    pderiv i (fermatQuarticCharacteristicThreePolynomial R) =
      ((4 : ℕ) : MvPolynomial (Fin 4) R) * X i ^ 3 := by
  rw [fermatQuarticCharacteristicThreePolynomial, map_sum, Finset.sum_eq_single i]
  · simp only [pderiv_pow, pderiv_X_self, mul_one, Nat.reduceSub]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- In characteristic three, the `i`-th partial derivative of the Fermat quartic
evaluates to `v i ^ 3`. -/
@[simp↓]
theorem eval_pderiv_fermatQuarticCharacteristicThreePolynomial {R : Type*}
    [CommSemiring R] [CharP R 3] (v : Fin 4 → R) (i : Fin 4) :
    eval v (pderiv i (fermatQuarticCharacteristicThreePolynomial R)) = v i ^ 3 := by
  have h4 : ((4 : ℕ) : R) = 1 := by
    rw [Nat.cast_succ, CharP.cast_eq_zero R 3, zero_add]
  simp only [fermatQuarticCharacteristicThreePolynomial_pderiv, map_mul, map_natCast,
    map_pow, eval_X, h4, one_mul]

/-- Over a reduced commutative semiring of characteristic three, a nonzero coordinate
vector has a nonzero evaluated partial derivative of the Fermat quartic. -/
theorem exists_eval_pderiv_fermatQuarticCharacteristicThreePolynomial_ne_zero {R : Type*}
    [CommSemiring R] [CharP R 3] [IsReduced R] {v : Fin 4 → R} (hv : v ≠ 0) :
    ∃ i, eval v (pderiv i (fermatQuarticCharacteristicThreePolynomial R)) ≠ 0 := by
  by_contra! h
  apply hv
  funext i
  have hcube : v i ^ 3 = 0 := by
    simpa only [eval_pderiv_fermatQuarticCharacteristicThreePolynomial] using h i
  exact IsNilpotent.eq_zero ⟨3, hcube⟩

end TauCeti
