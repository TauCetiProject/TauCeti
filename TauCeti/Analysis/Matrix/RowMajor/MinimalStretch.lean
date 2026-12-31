/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.RowMajor
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm

/-!
# The minimal stretch of a reshaped vector

For `x` in `EuclideanSpace 𝕜 (m × n)`, with `𝕜` the real or complex numbers, the minimal stretch of
the matrix `EuclideanSpace.toMatrix x` is its smallest singular value.

* `EuclideanSpace.minimalStretch_toMatrix_of_subsingleton`: a matrix with a single column has one
  singular value, the Euclidean length of that column. So the minimal stretch of
  `EuclideanSpace.toMatrix x` is `‖x‖` when `n` has exactly one element. This also holds for empty
  `n`, where both sides are `0`.
* `EuclideanSpace.lipschitzWith_minimalStretch_toMatrix`: the smallest singular value of
  `EuclideanSpace.toMatrix x` is `1`-Lipschitz in `x`.
* `MeasureTheory.Integrable.minimalStretch_toMatrix`: the smallest singular value of a random
  matrix with integrable entries is integrable.
-/

public section

open MeasureTheory

namespace EuclideanSpace

/-- The minimal stretch of a reshaped vector with at most one column is the norm of the vector.
Without columns both sides are `0`. -/
@[simp↓]
theorem minimalStretch_toMatrix_of_subsingleton {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Subsingleton n] [Fintype n] [DecidableEq n] (x : EuclideanSpace 𝕜 (m × n)) :
    (toMatrix x).toEuclideanLin.minimalStretch = ‖x‖ := by
  cases isEmpty_or_nonempty n
  · simp [EuclideanSpace.norm_eq]
  · have := uniqueOfSubsingleton (Classical.arbitrary n)
    rw [LinearMap.minimalStretch_eq_norm_apply_of_finrank_eq_one _ (by simp)
      (x := EuclideanSpace.single default 1) (by simp)]
    simp [EuclideanSpace.norm_eq, Fintype.sum_prod_type]

open scoped Matrix.Norms.L2Operator in
/-- The smallest singular value of the matrix `EuclideanSpace.toMatrix x` is a `1`-Lipschitz
function of `x`. -/
theorem lipschitzWith_minimalStretch_toMatrix {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] :
    LipschitzWith 1 fun x : EuclideanSpace 𝕜 (m × n) ↦
      (toMatrix x).toEuclideanLin.minimalStretch := by
  have hiso := Matrix.isometry_toEuclideanLin_trans_toContinuousLinearMap (𝕜 := 𝕜) (m := m) (n := n)
  simpa only [Function.comp_def, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap,
    mul_one] using (LinearMap.lipschitzWith_minimalStretch.comp hiso.lipschitzWith).comp
      lipschitzWith_toMatrix_l2_opNorm

/-- The smallest singular value of a random real or complex matrix with integrable entries is
integrable. -/
theorem _root_.MeasureTheory.Integrable.minimalStretch_toMatrix {𝕜 m n Ω : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace 𝕜 (m × n)} (hX : Integrable X P) :
    Integrable (fun ω ↦ (toMatrix (X ω)).toEuclideanLin.minimalStretch) P :=
  memLp_one_iff_integrable.1 <| (lipschitzWith_minimalStretch_toMatrix (𝕜 := 𝕜) (m := m)
    (n := n)).comp_memLp (by simp) (memLp_one_iff_integrable.2 hX)

end EuclideanSpace
