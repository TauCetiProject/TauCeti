/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Ultra.Mul

/-!
# Local heights of matrices and their duals

For an invertible matrix, include both its entries and the entries of its inverse.
Transposing the latter block has no effect on either of the norms. At a finite
place take the maximum norm. At infinity take the Hilbert-Schmidt norm, before
raising to the multiplicity of the place. We give the empty matrix height one.

These are the local factors of the height used to test moderate growth on an
adelic group. Apply Arthur's matrix norms to an embedding together with its
dual, so that the local height is invariant under inversion.

## References

* James Arthur, *An introduction to the trace formula*, Clay Mathematics Proceedings 4
  (2005), [§13, p. 70](https://www.claymath.org/library/cw/arthur/pdf/62.pdf#page=70).
-/

public section

noncomputable section

open scoped MatrixGroups NNReal

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [SeminormedRing R] (x y : GL n R)

section Nonarchimedean

open scoped Matrix.Norms.Elementwise

/-- Supremum norm of the entries of a matrix and its inverse, with lower bound one. -/
def nonarchimedeanHeight : ℝ := max 1 (max ‖x.val‖ ‖(x⁻¹).val‖)

theorem nonarchimedeanHeight_def :
    x.nonarchimedeanHeight = max 1 (max ‖x.val‖ ‖(x⁻¹).val‖) :=
  (rfl)

theorem norm_val_le_nonarchimedeanHeight : ‖x.val‖ ≤ x.nonarchimedeanHeight :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem norm_inv_val_le_nonarchimedeanHeight : ‖(x⁻¹).val‖ ≤ x.nonarchimedeanHeight :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_nonarchimedeanHeight : 1 ≤ x.nonarchimedeanHeight :=
  le_max_left _ _

/-- Inversion preserves the nonarchimedean local height. -/
@[simp]
theorem nonarchimedeanHeight_inv : (x⁻¹).nonarchimedeanHeight = x.nonarchimedeanHeight := by
  unfold nonarchimedeanHeight
  rw [inv_inv, max_comm ‖(x⁻¹).val‖]

@[simp]
theorem nonarchimedeanHeight_of_isEmpty [IsEmpty n] : x.nonarchimedeanHeight = 1 := by
  simp [nonarchimedeanHeight, Subsingleton.elim x.val 0, Subsingleton.elim (x⁻¹).val 0]

@[simp]
theorem nonarchimedeanHeight_one [NormOneClass R] :
    nonarchimedeanHeight (1 : GL n R) = 1 := by
  cases isEmpty_or_nonempty n
  · exact nonarchimedeanHeight_of_isEmpty _
  · simp [nonarchimedeanHeight]

/-- A finite factor is one exactly when the matrix and its inverse have
all their entries in the closed unit ball. -/
theorem nonarchimedeanHeight_eq_one_iff :
    x.nonarchimedeanHeight = 1 ↔ ‖x.val‖ ≤ 1 ∧ ‖(x⁻¹).val‖ ≤ 1 := by
  rw [nonarchimedeanHeight, max_eq_left_iff, max_le_iff]

variable [IsUltrametricDist R]

/-- No truncation is necessary at a finite place in positive rank. -/
theorem nonarchimedeanHeight_eq_max [NormOneClass R] [Nonempty n] :
    x.nonarchimedeanHeight = max ‖x.val‖ ‖(x⁻¹).val‖ := by
  apply max_eq_right
  by_contra! h
  have hm := elementwise_norm_mul_le_of_isUltrametricDist x.val (x⁻¹).val
  rw [show x.val * (x⁻¹).val = 1 from x.val_inv] at hm
  rw [norm_one] at hm
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h
  exact hm.not_gt <| (mul_le_of_le_one_right (norm_nonneg _) hb.le).trans_lt ha

/-- The nonarchimedean local height is submultiplicative for an ultrametric norm. -/
theorem nonarchimedeanHeight_mul_le :
    (x * y).nonarchimedeanHeight ≤ x.nonarchimedeanHeight * y.nonarchimedeanHeight := by
  have hx := x.one_le_nonarchimedeanHeight
  have hy := y.one_le_nonarchimedeanHeight
  refine max_le (one_le_mul_of_one_le_of_one_le hx hy) (max_le ?_ ?_)
  · exact (elementwise_norm_mul_le_of_isUltrametricDist x.val y.val).trans
      (mul_le_mul x.norm_val_le_nonarchimedeanHeight y.norm_val_le_nonarchimedeanHeight
        (norm_nonneg _) (zero_le_one.trans hx))
  · rw [mul_comm]
    exact (elementwise_norm_mul_le_of_isUltrametricDist (y⁻¹).val (x⁻¹).val).trans
      (mul_le_mul y.norm_inv_val_le_nonarchimedeanHeight x.norm_inv_val_le_nonarchimedeanHeight
        (norm_nonneg _) (zero_le_one.trans hy))

end Nonarchimedean

section Archimedean

open scoped Matrix.Norms.Frobenius

/-- Hilbert-Schmidt norm of a matrix and its inverse taken together, with lower bound one,
before raising to the local multiplicity. -/
def archimedeanHeight : ℝ := max 1 (Real.sqrt (‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2))

theorem archimedeanHeight_def :
    x.archimedeanHeight = max 1 (Real.sqrt (‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2)) :=
  (rfl)

theorem norm_val_le_archimedeanHeight : ‖x.val‖ ≤ x.archimedeanHeight := by
  refine le_trans ?_ (le_max_right _ _)
  exact (Real.sqrt_sq (norm_nonneg x.val)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

theorem norm_inv_val_le_archimedeanHeight : ‖(x⁻¹).val‖ ≤ x.archimedeanHeight := by
  refine le_trans ?_ (le_max_right _ _)
  exact (Real.sqrt_sq (norm_nonneg (x⁻¹).val)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

theorem one_le_archimedeanHeight : 1 ≤ x.archimedeanHeight :=
  le_max_left _ _

/-- Inversion preserves the archimedean local height. -/
@[simp]
theorem archimedeanHeight_inv : (x⁻¹).archimedeanHeight = x.archimedeanHeight := by
  unfold archimedeanHeight
  rw [inv_inv, add_comm]

@[simp]
theorem archimedeanHeight_of_isEmpty [IsEmpty n] : x.archimedeanHeight = 1 := by
  simp [archimedeanHeight, Subsingleton.elim x.val 0, Subsingleton.elim (x⁻¹).val 0]

/-- In positive rank the norm of the two blocks is already at least one. -/
theorem archimedeanHeight_eq_sqrt [NormOneClass R] [Nonempty n] :
    x.archimedeanHeight = Real.sqrt (‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have hm := (norm_apply_le_frobenius_norm (x.val * (x⁻¹).val) i i).trans
    (frobenius_norm_mul_le _ _)
  rw [show x.val * (x⁻¹).val = 1 from x.val_inv, Matrix.one_apply_eq, norm_one] at hm
  apply max_eq_right
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg (‖x.val‖ - ‖(x⁻¹).val‖)]

/-- In positive rank the archimedean height of the identity is `√(2 * Fintype.card n)`. -/
@[simp]
theorem archimedeanHeight_one [NormOneClass R] [Nonempty n] :
    archimedeanHeight (1 : GL n R) = Real.sqrt (2 * Fintype.card n) := by
  have h : ‖(1 : Matrix n n R)‖ = Real.sqrt (Fintype.card n) := by
    simpa using congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (frobenius_nnNorm_one (n := n) (α := R))
  rw [archimedeanHeight_eq_sqrt, inv_one, Units.val_one, h, Real.sq_sqrt (by positivity),
    two_mul]

/-- The archimedean local height is submultiplicative. -/
theorem archimedeanHeight_mul_le :
    (x * y).archimedeanHeight ≤ x.archimedeanHeight * y.archimedeanHeight := by
  have hx := x.one_le_archimedeanHeight
  have hy := y.one_le_archimedeanHeight
  refine max_le (one_le_mul_of_one_le_of_one_le hx hy) ?_
  refine le_trans ?_ (mul_le_mul (le_max_right _ _) (le_max_right _ _) (Real.sqrt_nonneg _)
    (zero_le_one.trans hx))
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h₁ := frobenius_norm_mul_le x.val y.val
  have h₂ := frobenius_norm_mul_le (y⁻¹).val (x⁻¹).val
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)).trans ?_
  nlinarith [mul_nonneg (sq_nonneg ‖x.val‖) (sq_nonneg ‖(y⁻¹).val‖),
    mul_nonneg (sq_nonneg ‖(x⁻¹).val‖) (sq_nonneg ‖y.val‖)]

end Archimedean

end Matrix.GeneralLinearGroup
