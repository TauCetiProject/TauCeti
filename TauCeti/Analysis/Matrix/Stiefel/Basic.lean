/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Gram defect of a tangent step

If `Yᵀ Z + Zᵀ Y = 0`, then `Matrix.frobenius_norm_one_sub_transpose_add_mul_self_le_of_tangent`
bounds the Gram defect of `Y + Z` by the defect of `Y` plus `‖Z‖²`. The columns of `Y`
need not be orthonormal.
-/

public section

namespace Matrix

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A tangent step increases the Gram defect by at most the squared step length. -/
theorem frobenius_norm_one_sub_transpose_add_mul_self_le_of_tangent
    {Y Z : Matrix m n ℝ} (hYZ : Yᵀ * Z + Zᵀ * Y = 0) :
    ‖1 - (Y + Z)ᵀ * (Y + Z)‖ ≤ ‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2 := by
  rw [Y.transpose_add_mul_self_eq_add_of_tangent hYZ, ← sub_sub, sq]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  simpa only [frobenius_norm_transpose] using frobenius_norm_mul Zᵀ Z

end Matrix
