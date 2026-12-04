/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Entrywise height of two-by-two matrices

With the norm from `Matrix.Norms.Elementwise`, `Matrix.norm_mul_le_two_mul_norm` bounds
the height of a product, and `Matrix.norm_inv_eq_norm_of_det_eq_one` shows that inversion
preserves the height at determinant one. The latter uses `Matrix.norm_adjugate_fin_two`.
For this height on integral matrices, see Bakker and Tsimerman, *p-torsion monodromy
representations of elliptic curves over geometric function fields*, §3.3, p. 721.
-/

public section

open scoped Matrix.Norms.Elementwise

namespace Matrix

/-- The entrywise norm of a product is bounded by the cardinality of its inner dimension
 times the product of the entrywise norms. -/
theorem norm_mul_le_card_mul_norm {R m k n : Type*} [NonUnitalSeminormedRing R]
    [Fintype m] [Fintype k] [Fintype n] (A : Matrix m k R) (B : Matrix k n R) :
    ‖A * B‖ ≤ (Fintype.card k : ℝ) * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 ?_
  intro i j
  have h (x : k) : ‖A i x * B x j‖ ≤ ‖A‖ * ‖B‖ :=
    (norm_mul_le _ _).trans
      (mul_le_mul (norm_apply_le_norm A) (norm_apply_le_norm B)
        (norm_nonneg _) (norm_nonneg _))
  rw [Matrix.mul_apply]
  calc
    ‖∑ x, A i x * B x j‖ ≤ ∑ x, ‖A i x * B x j‖ := norm_sum_le _ _
    _ ≤ ∑ _x : k, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun x _ => h x
    _ = (Fintype.card k : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc]

/-- The entrywise norm of a product with inner dimension two is bounded by twice the product
of the entrywise norms. -/
theorem norm_mul_le_two_mul_norm {R m n : Type*} [NonUnitalSeminormedRing R]
    [Fintype m] [Fintype n] (A : Matrix m (Fin 2) R) (B : Matrix (Fin 2) n R) :
    ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  simpa using norm_mul_le_card_mul_norm A B

/-- The adjugate of a two-by-two matrix has the same entrywise norm as the original matrix. -/
@[simp] theorem norm_adjugate_fin_two {R : Type*} [SeminormedCommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : ‖A.adjugate‖ = ‖A‖ := by
  simp only [norm_eq_sup_sup_nnNorm, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton,
    adjugate_fin_two, of_apply, cons_val_zero, cons_val_one, nnNorm_neg]
  ac_rfl

/-- A two-by-two matrix with determinant one and its inverse have the same entrywise norm. -/
theorem norm_inv_eq_norm_of_det_eq_one {R : Type*} [SeminormedCommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) : ‖A⁻¹‖ = ‖A‖ := by
  have hinv : A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]
  rw [hinv, norm_adjugate_fin_two]

end Matrix
