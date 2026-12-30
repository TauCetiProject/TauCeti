/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuous linear maps on a product with a Euclidean space

The restriction of a continuous linear map on `M × 𝕜ⁿ` to the second factor is determined by the
values on the standard basis vectors (`ContinuousLinearMap.apply_zero_mk_eq_sum`). For `M = ℝ` and
real scalars this expands the spatial derivative of a function on the spacetime `ℝ × ℝⁿ` in partial
derivatives.
-/

public section

namespace ContinuousLinearMap

/-- A continuous linear map on `M × 𝕜ⁿ` is given on vectors `(0, w)` by the coordinates of `w` and
its values on the standard basis vectors: `A (0, w) = ∑ i, wᵢ A (0, eᵢ)`. -/
theorem apply_zero_mk_eq_sum {𝕜 ι M F : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [Module 𝕜 M] [TopologicalSpace M]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    (A : (M × EuclideanSpace 𝕜 ι) →L[𝕜] F) (w : EuclideanSpace 𝕜 ι) :
    A (0, w) = ∑ i, w i • A (0, EuclideanSpace.single i 1) := by
  simpa [map_sum] using (congrArg (A.comp (ContinuousLinearMap.inr 𝕜 M _))
    ((EuclideanSpace.basisFun ι 𝕜).sum_repr w)).symm

end ContinuousLinearMap
