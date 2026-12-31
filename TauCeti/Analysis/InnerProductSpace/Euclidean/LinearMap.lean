/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuous linear maps on Euclidean space

A continuous linear map on `𝕜ⁿ` is determined by its values on the standard basis vectors
(`ContinuousLinearMap.apply_eq_sum_single`). For the derivative of a function this is the expansion
in partial derivatives. Applied to `A ∘ inr` it expands a map `A` on a product `M × 𝕜ⁿ` on the
vectors `(0, w)`, for instance the spatial derivative of a function on the spacetime `ℝ × ℝⁿ`.
-/

public section

namespace ContinuousLinearMap

/-- A continuous linear map on `𝕜ⁿ` is given by the coordinates of the vector and its values on the
standard basis vectors: `L w = ∑ i, wᵢ L eᵢ`. -/
theorem apply_eq_sum_single {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    (L : EuclideanSpace 𝕜 ι →L[𝕜] F) (w : EuclideanSpace 𝕜 ι) :
    L w = ∑ i, w i • L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι 𝕜).sum_repr w]
  simp

end ContinuousLinearMap
