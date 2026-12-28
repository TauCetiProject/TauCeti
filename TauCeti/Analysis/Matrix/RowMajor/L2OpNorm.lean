/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.RowMajor
import TauCeti.Data.Real.Supremum

/-!
# Frobenius and operator norms of reshaped vectors

`EuclideanSpace.frobenius_norm_toMatrix` identifies the Frobenius norm of a matrix with
the ℓ² norm of its entries. For real or complex matrices,
`EuclideanSpace.lipschitzWith_toMatrix_l2_opNorm` lets a Lipschitz estimate in the operator
norm pass to Euclidean coordinates with the same constant. This applies in particular to
the largest singular value.

For a set `K` of vectors of norm at most `R`, the largest and the smallest stretch of the
reshaped matrix on `K`, `sup_{u ∈ K} ‖toMatrix x u‖` and `inf_{u ∈ K} ‖toMatrix x u‖`, are
`R`-Lipschitz in `x` (`EuclideanSpace.lipschitzWith_iSup_norm_toEuclideanLin_toMatrix` and
`EuclideanSpace.lipschitzWith_iInf_norm_toEuclideanLin_toMatrix`). These are the restricted
singular values on which Gaussian concentration acts.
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

section Restricted

open scoped NNReal

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Applying the reshaped matrix to a vector of norm at most `R` is an `R`-Lipschitz operation
in the coordinates, measured in norm. -/
private theorem abs_norm_toEuclideanLin_toMatrix_sub_le (x y : EuclideanSpace 𝕜 (m × n))
    {u : EuclideanSpace 𝕜 n} {R : ℝ} (hu : ‖u‖ ≤ R) :
    |‖(toMatrix x).toEuclideanLin u‖ - ‖(toMatrix y).toEuclideanLin u‖| ≤ R * dist x y := by
  have hxy : ‖toMatrix x - toMatrix y‖ ≤ ‖x - y‖ := by
    simpa using lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_toMatrix_l2_opNorm (𝕜 := 𝕜)) x y
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← LinearMap.sub_apply, ← map_sub, dist_eq_norm, mul_comm R]
  exact ((toMatrix x - toMatrix y).l2_opNorm_mulVec u).trans
    (mul_le_mul hxy hu (norm_nonneg u) (norm_nonneg _))

/-- For a set `K` in the closed ball of radius `R`, the largest stretch
`sup_{u ∈ K} ‖toMatrix x u‖` of the reshaped matrix is `R`-Lipschitz in the Euclidean coordinates
`x`. For empty `K` it is the constant `0`. -/
theorem lipschitzWith_iSup_norm_toEuclideanLin_toMatrix {K : Set (EuclideanSpace 𝕜 n)}
    {R : ℝ≥0} (hK : ∀ u ∈ K, ‖u‖ ≤ R) :
    LipschitzWith R fun x : EuclideanSpace 𝕜 (m × n) ↦
      ⨆ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace 𝕜 n)‖ :=
  LipschitzWith.of_dist_le_mul fun x y ↦ Real.abs_iSup_sub_iSup_le_of_abs_le (by positivity)
    fun u ↦ abs_norm_toEuclideanLin_toMatrix_sub_le x y (hK u u.property)

/-- For a set `K` in the closed ball of radius `R`, the smallest stretch
`inf_{u ∈ K} ‖toMatrix x u‖` of the reshaped matrix is `R`-Lipschitz in the Euclidean coordinates
`x`. For empty `K` it is the constant `0`. -/
theorem lipschitzWith_iInf_norm_toEuclideanLin_toMatrix {K : Set (EuclideanSpace 𝕜 n)}
    {R : ℝ≥0} (hK : ∀ u ∈ K, ‖u‖ ≤ R) :
    LipschitzWith R fun x : EuclideanSpace 𝕜 (m × n) ↦
      ⨅ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace 𝕜 n)‖ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [Real.dist_eq, Set.image_univ, sInf_range] using
    Real.abs_sInf_image_sub_sInf_image_le_of_abs_le (U := Set.univ) (by positivity)
      fun (u : K) _ ↦ abs_norm_toEuclideanLin_toMatrix_sub_le x y (hK u u.property)

end Restricted

end EuclideanSpace
