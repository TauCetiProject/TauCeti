/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# The negative index of a binary quadratic form

For a quadratic form `Q` on `K²` over a linearly ordered field, given in coordinates as
`Q u = a u₀² + b u₀ u₁ + c u₁²`, the negative index of inertia is `1` when the discriminant
`b² - 4 a c` is positive, and otherwise is read off from the sign of `a` when `a ≠ 0`: `0` for
`0 < a` and `2` for `a < 0` with negative discriminant (Sylvester's criterion in dimension two).
These signs do not cover every form: with `a = 0` and vanishing discriminant, `Q = c u₁²` has
index `1` if `c < 0` and `0` otherwise, and with `a < 0` and vanishing discriminant the index is
`1`.

## Main results

* `QuadraticForm.sigNeg_eq_zero_of_discrim_nonpos`: `0 < a` and `discrim a b c ≤ 0` give
  `sigNeg Q = 0`.
* `QuadraticForm.sigNeg_eq_one_of_discrim_pos`: `0 < discrim a b c` gives `sigNeg Q = 1`.
* `QuadraticForm.sigNeg_eq_two_of_discrim_neg`: `a < 0` and `discrim a b c < 0` give
  `sigNeg Q = 2`.
* `LinearMap.BilinForm.sigPos_eq_one_of_det_toMatrix_neg` and
  `LinearMap.BilinForm.sigNeg_eq_one_of_det_toMatrix_neg`: a bilinear form on a two-dimensional
  space whose Gram determinant is negative has one positive and one negative square.
-/

public section

namespace QuadraticForm

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {Q : QuadraticForm K (Fin 2 → K)} {a b c : K}

/-- A binary quadratic form with positive leading coefficient and non-positive discriminant has
negative index `0`. -/
theorem sigNeg_eq_zero_of_discrim_nonpos
    (hQ : ∀ u, Q u = a * u 0 ^ 2 + b * u 0 * u 1 + c * u 1 ^ 2) (ha : 0 < a)
    (hd : discrim a b c ≤ 0) : sigNeg Q = 0 :=
  (forall_nonneg_iff_sigNeg_eq_zero Q).1 fun u ↦ (hQ u).symm ▸ nonneg_of_discrim_le_zero ha hd _ _

/-- A binary quadratic form of positive discriminant has negative index `1`: it takes a negative
value, and it is positive definite on the line through a vector of positive value. -/
theorem sigNeg_eq_one_of_discrim_pos
    (hQ : ∀ u, Q u = a * u 0 ^ 2 + b * u 0 * u 1 + c * u 1 ^ 2) (hd : 0 < discrim a b c) :
    sigNeg Q = 1 := by
  obtain ⟨x, y, hneg⟩ := exists_neg_of_discrim_pos hd
  obtain ⟨x', y', hpos⟩ := exists_neg_of_discrim_pos (a := -a) (b := -b) (c := -c)
    (by rwa [discrim_neg])
  replace hneg : Q ![x, y] < 0 := by simpa [hQ] using hneg
  replace hpos : 0 < Q ![x', y'] := by
    rw [hQ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h ↦
    ((forall_nonneg_iff_sigNeg_eq_zero Q).2 h _).not_gt hneg)
  have hp : ![x', y'] ≠ 0 := fun h ↦ by simp [h] at hpos
  have := sigNeg_le_sigNeg_restrict_add Q (K ∙ ![x', y'])
  rwa [sigNeg_eq_zero_of_posDef (QuadraticMap.posDef_restrict_span_singleton hpos),
    finrank_span_singleton hp, Module.finrank_fin_fun] at this

/-- A binary quadratic form with negative leading coefficient and negative discriminant has
negative index `2`: its negation is positive definite. -/
theorem sigNeg_eq_two_of_discrim_neg
    (hQ : ∀ u, Q u = a * u 0 ^ 2 + b * u 0 * u 1 + c * u 1 ^ 2) (ha : a < 0)
    (hd : discrim a b c < 0) : sigNeg Q = 2 := by
  rw [← sigPos_neg, sigPos_eq_finrank_of_posDef, Module.finrank_fin_fun]
  intro u hu
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra! h
    exact hu (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  have := pos_of_discrim_lt_zero (neg_pos.2 ha) (b := -b) (c := -c) (by rwa [discrim_neg]) hu'
  rw [neg_apply, hQ]
  linarith

end QuadraticForm

namespace LinearMap.BilinForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] {B : LinearMap.BilinForm K M}

/-- A bilinear form, not necessarily symmetric, whose Gram matrix in a basis of two vectors has
negative determinant has negative index `1`. -/
theorem sigNeg_eq_one_of_det_toMatrix_neg (e : Module.Basis (Fin 2) K M)
    (hdet : (B.toMatrix e).det < 0) : sigNeg B.toQuadraticMap = 1 := by
  rw [← sigNeg_toMatrix e]
  rw [Matrix.det_fin_two] at hdet
  generalize B.toMatrix e = A at hdet ⊢
  refine QuadraticForm.sigNeg_eq_one_of_discrim_pos (a := A 0 0) (b := A 0 1 + A 1 0)
    (c := A 1 1) (fun u ↦ ?_) ?_
  · simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply, Fin.sum_univ_two]
    ring
  · -- The discriminant is `(A₀₁ - A₁₀)² - 4 det A`.
    rw [discrim]
    nlinarith [sq_nonneg (A 0 1 - A 1 0)]

/-- A bilinear form, not necessarily symmetric, whose Gram matrix in a basis of two vectors has
negative determinant has positive index `1`. -/
theorem sigPos_eq_one_of_det_toMatrix_neg (e : Module.Basis (Fin 2) K M)
    (hdet : (B.toMatrix e).det < 0) : sigPos B.toQuadraticMap = 1 := by
  rw [← sigNeg_neg, ← LinearMap.BilinMap.toQuadraticMap_neg]
  refine sigNeg_eq_one_of_det_toMatrix_neg e ?_
  rw [Matrix.det_fin_two] at hdet ⊢
  simpa [toMatrix_apply] using hdet

end LinearMap.BilinForm
