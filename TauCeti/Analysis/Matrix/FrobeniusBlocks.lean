/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Frobenius norm of a matrix in blocks

For product-indexed matrices, the squared Frobenius norm is the sum of the squared norms
of the rectangular blocks. This allows an operator error to be estimated block by block.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

/-- The squared Frobenius norm is the sum of the squared Frobenius norms of the blocks.
The row and column partitions can have different index types and block sizes. -/
theorem frobenius_norm_sq_eq_sum_submatrix_prod {α A B I J : Type*}
    [SeminormedAddCommGroup α] [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (M : Matrix (A × I) (B × J) α) :
    ‖M‖ ^ 2 = ∑ a, ∑ b, ‖M.submatrix (Prod.mk a) (Prod.mk b)‖ ^ 2 := by
  simp_rw [frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fintype.sum_prod_type, submatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end Matrix
