/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution

/-!
# The integral of a convolution

For an `A`-valued Haar measure `μ` on a Hausdorff topological group `G` and locally constant
functions `f₁`, `f₂` with compact support, `∫ (f₁ ⋆ f₂) dμ = (∫ f₁ dμ) (∫ f₂ dμ)`. The convolution
integrates the kernel `(x, y) ↦ f₁(y) f₂(y⁻¹x)` in `y`; by Fubini one may integrate in `x` first,
and left invariance of `μ` gives `∫ f₁(y) f₂(y⁻¹x) dμ(x) = f₁(y) ∫ f₂ dμ`. Only left invariance is
used, so no unimodularity is needed.

## Main results

* `TauCeti.HaarMeasureWithValues.integralLeft_convolutionKernel`: integrating the convolution
  kernel in the first variable gives `(∫ f₂) • f₁`.
* `TauCeti.HaarMeasureWithValues.integral_convolution`: `∫ (f₁ ⋆ f₂) = (∫ f₁) (∫ f₂)`.
* `TauCeti.HeckeAlgebra.integral_mul`: the same in the Hecke algebra.
-/

public section

open LocallyConstant

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] (μ : HaarMeasureWithValues A G)

/-- Integrating the convolution kernel `(x, y) ↦ f₁(y) f₂(y⁻¹x)` in `x` gives `f₁(y) ∫ f₂`, by
left invariance of `μ`. -/
theorem integralLeft_convolutionKernel (f₁ f₂ : compactlySupported A G A) :
    integralLeft A μ (convolutionKernel f₁ f₂) = μ.integral f₂ • f₁ := by
  refine Subtype.ext (LocallyConstant.ext fun y ↦ ?_)
  have hslice : compactlySupported.sliceLeft A A y (convolutionKernel f₁ f₂) =
      (f₁ : LocallyConstant G A) y • compactlySupportedRep A G G A y f₂ := by
    refine Subtype.ext (LocallyConstant.ext fun x ↦ ?_)
    simp [compactlySupported.sliceLeft_apply, compactlySupportedRep_apply_coe]
  rw [integralLeft_apply, hslice, map_smul, integral_compactlySupportedRep, smul_eq_mul]
  simp [mul_comm]

/-- **The integral of a convolution** is the product of the integrals:
`∫ (f₁ ⋆ f₂) dμ = (∫ f₁ dμ) (∫ f₂ dμ)`. -/
theorem integral_convolution (f₁ f₂ : compactlySupported A G A) :
    μ.integral (μ.convolution f₁ f₂) = μ.integral f₁ * μ.integral f₂ := by
  rw [convolution_eq_integralRight, integral_integralRight, ← integral_integralLeft,
    integralLeft_convolutionKernel, map_smul, smul_eq_mul, mul_comm]

end HaarMeasureWithValues

namespace HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {μ : HaarMeasureWithValues A G}

/-- The integral of a product in the Hecke algebra is the product of the integrals. -/
theorem integral_mul (f₁ f₂ : HeckeAlgebra μ) :
    μ.integral (f₁ * f₂).toCompactlySupported =
      μ.integral f₁.toCompactlySupported * μ.integral f₂.toCompactlySupported := by
  rw [toCompactlySupported_mul, HaarMeasureWithValues.integral_convolution]

end HeckeAlgebra

end TauCeti
