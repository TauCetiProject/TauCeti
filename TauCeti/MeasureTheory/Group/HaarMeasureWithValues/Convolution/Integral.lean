/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Hecke.Action

/-!
# The integral of a convolution

For an `A`-valued Haar measure `μ` on a Hausdorff topological group `G` and locally constant
functions `f₁`, `f₂` with compact support, `∫ (f₁ ⋆ f₂) dμ = (∫ f₁ dμ) (∫ f₂ dμ)`. This is the
integrated action of the trivial representation of `G` on `A`, which acts through the integral
(`TauCeti.HaarMeasureWithValues.integratedAction_trivial`), turning convolution into composition
(`TauCeti.HaarMeasureWithValues.integratedAction_convolution`). Only left invariance of `μ` is
used, so no unimodularity is needed.

## Main results

* `TauCeti.HaarMeasureWithValues.integral_convolution`: `∫ (f₁ ⋆ f₂) = (∫ f₁) (∫ f₂)`.
* `TauCeti.HeckeAlgebra.integral_mul`: the same in the Hecke algebra.
-/

public section

open LocallyConstant

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] (μ : HaarMeasureWithValues A G)

/-- **The integral of a convolution** is the product of the integrals:
`∫ (f₁ ⋆ f₂) dμ = (∫ f₁ dμ) (∫ f₂ dμ)`. -/
@[simp]
theorem integral_convolution (f₁ f₂ : compactlySupported A G A) :
    μ.integral (μ.convolution f₁ f₂) = μ.integral f₁ * μ.integral f₂ := by
  simpa using integratedAction_convolution μ (Representation.trivial A G A) f₁ f₂ 1

end HaarMeasureWithValues

namespace HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {μ : HaarMeasureWithValues A G}

/-- The integral of a product in the Hecke algebra is the product of the integrals. -/
theorem integral_mul (f₁ f₂ : HeckeAlgebra μ) :
    μ.integral (f₁ * f₂).toCompactlySupported =
      μ.integral f₁.toCompactlySupported * μ.integral f₂.toCompactlySupported := by
  simp

end HeckeAlgebra

end TauCeti
