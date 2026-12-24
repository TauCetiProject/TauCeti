/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.RowMajor

/-!
# The minimal stretch of a reshaped vector with at most one column

`EuclideanSpace.minimalStretch_toMatrix_of_subsingleton`: a matrix with a single column has one
singular value, the Euclidean length of that column. So the minimal stretch of
`EuclideanSpace.toMatrix x`, for `x` in `EuclideanSpace 𝕜 (m × n)` and `n` with exactly one element,
is `‖x‖`. This also holds for empty `n`, where both sides are `0`.
-/

public section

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

end EuclideanSpace
