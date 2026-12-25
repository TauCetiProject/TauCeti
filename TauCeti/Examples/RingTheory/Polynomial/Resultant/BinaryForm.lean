/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm

/-!
# Checks for the resultant of binary forms and common zeros

* `(X₀², X₀ X₁)` share the zero `[0 : 1]`, so their resultant vanishes
  (`TauCeti.Examples.BinaryForm.binaryResultant_X_sq_X_mul_X`).
* The forms `(X₀ (X₀² + X₁²), X₁ (X₀² + X₁²))` over `ℚ` have no common nonzero zero in `ℚ²`
  (`TauCeti.Examples.BinaryForm.eq_zero_of_eval_X_mul_eq_zero`), but their resultant vanishes,
  because of the common zeros `[± i : 1]` over an algebraic closure
  (`TauCeti.Examples.BinaryForm.binaryResultant_X_mul_X_mul`). The criterion
  `MvPolynomial.IsHomogeneous.binaryResultant_eq_zero_iff` therefore needs common zeros over an
  algebraically closed field, not over `K` itself.
-/

open MvPolynomial

public section

namespace TauCeti.Examples.BinaryForm

/-- `Res_{2,2}(X₀², X₀ X₁) = 0`: both forms vanish at `[0 : 1]`. -/
theorem binaryResultant_X_sq_X_mul_X :
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).binaryResultant (X 0 * X 1) 2 2 = 0 :=
  ((isHomogeneous_X_pow 0 2).binaryResultant_eq_zero_iff (AlgebraicClosure ℚ)
    ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)) (.inl two_ne_zero)).mpr
    ⟨![0, 1], by simp [funext_iff], by simp, by simp⟩

/-- `X₀² + X₁²` is homogeneous of degree `2`. -/
theorem isHomogeneous_X_sq_add_X_sq :
    (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 :=
  (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)

/-- The forms `X₀ (X₀² + X₁²)` and `X₁ (X₀² + X₁²)` have no common nonzero zero in `ℚ²`. -/
theorem eq_zero_of_eval_X_mul_eq_zero {x : Fin 2 → ℚ}
    (h₀ : eval x (X 0 * (X 0 ^ 2 + X 1 ^ 2)) = 0) (h₁ : eval x (X 1 * (X 0 ^ 2 + X 1 ^ 2)) = 0) :
    x = 0 := by
  simp only [map_mul, map_add, map_pow, eval_X, mul_eq_zero] at h₀ h₁
  have h : x 0 ^ 2 + x 1 ^ 2 = 0 → x 0 = 0 ∧ x 1 = 0 := fun h ↦ by
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i
  fin_cases i
  · rcases h₀ with h₀ | h₀
    exacts [h₀, (h h₀).1]
  · rcases h₁ with h₁ | h₁
    exacts [h₁, (h h₁).2]

/-- `Res_{3,3}(X₀ (X₀² + X₁²), X₁ (X₀² + X₁²)) = 0` over `ℚ`, although the two forms have no
common nonzero zero in `ℚ²` (`eq_zero_of_eval_X_mul_eq_zero`): they vanish at `[i : 1]`, where
`i² = -1` in an algebraic closure of `ℚ`. -/
theorem binaryResultant_X_mul_X_mul :
    (X 0 * (X 0 ^ 2 + X 1 ^ 2) : MvPolynomial (Fin 2) ℚ).binaryResultant
      (X 1 * (X 0 ^ 2 + X 1 ^ 2)) 3 3 = 0 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure ℚ)
  have hF := (isHomogeneous_X ℚ 0).mul isHomogeneous_X_sq_add_X_sq
  have hG := (isHomogeneous_X ℚ 1).mul isHomogeneous_X_sq_add_X_sq
  refine (hF.binaryResultant_eq_zero_iff (AlgebraicClosure ℚ) hG (.inl three_ne_zero)).mpr
    ⟨![i, 1], by simp [funext_iff], ?_, ?_⟩ <;>
  simp [sq, ← hi]

end TauCeti.Examples.BinaryForm
