/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.RowMajor

/-!
# Frobenius and operator norms of reshaped vectors

`EuclideanSpace.frobenius_norm_toMatrix` identifies the Frobenius norm of a matrix with
the ℓ² norm of its entries. For real or complex matrices,
`EuclideanSpace.lipschitzWith_toMatrix_l2_opNorm` lets a Lipschitz estimate in the operator
norm pass to Euclidean coordinates with the same constant. This applies in particular to
the largest singular value.
-/

public section

namespace EuclideanSpace

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of the reshaped matrix equals the ℓ² norm of the original vector. -/
@[simp↓]
theorem frobenius_norm_toMatrix {E m n : Type*} [SeminormedAddCommGroup E] [Fintype m]
    [Fintype n] (x : EuclideanSpace E (m × n)) : ‖toMatrix x‖ = ‖x‖ := by
  simp only [Matrix.frobenius_norm_def, toMatrix_apply, PiLp.norm_eq_of_L2,
    Fintype.sum_prod_type, Real.sqrt_eq_rpow, Real.rpow_two]

open scoped Matrix.Norms.L2Operator

/-- Reshaping a Euclidean vector into a matrix is 1-Lipschitz for the ℓ² operator norm. -/
theorem lipschitzWith_toMatrix_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] :
    LipschitzWith 1 (toMatrix : EuclideanSpace 𝕜 (m × n) ≃ Matrix m n 𝕜) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, ← toMatrix_sub]
  exact (Matrix.l2_opNorm_le_frobenius_norm _).trans_eq (frobenius_norm_toMatrix _)

end EuclideanSpace
