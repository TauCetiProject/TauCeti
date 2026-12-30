/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The derivative of a pair of maps in the product charts with values in `E × E'`

A product `M × N` of manifolds modelled on normed spaces `E` and `E'` has charts with values in
`E × E'` (`TauCeti.chartedSpaceProd`), for the model `𝓘(𝕜, E × E')`. This file reads the derivative
of a pair of maps `x ↦ (f x, g x)` into `M × N` in these charts.

## Main results

* `MDifferentiableAt.mfderiv_prodMk_chartedSpaceProd`: for the model `𝓘(𝕜, E × E')`, the
  derivative of `x ↦ (f x, g x)` is the pair of the derivatives of `f` and `g`.
-/

public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
  {E₀ H₀ X : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners 𝕜 E₀ H₀} [TopologicalSpace X] [ChartedSpace H₀ X]

attribute [local instance low] TauCeti.chartedSpaceProd

/-- **The derivative of a pair of maps**, in the product charts with values in `E × E'`. For the
model `𝓘(𝕜, E × E')`, the derivative of `x ↦ (f x, g x)` at a point where `f` and `g` are
differentiable is the pair of the derivatives of `f` and `g`, as linear maps. -/
theorem MDifferentiableAt.mfderiv_prodMk_chartedSpaceProd {f : X → M} {g : X → N} {x : X}
    (hf : MDifferentiableAt I₀ 𝓘(𝕜, E) f x) (hg : MDifferentiableAt I₀ 𝓘(𝕜, E') g x) :
    ((mfderiv I₀ 𝓘(𝕜, E × E') (fun x ↦ (f x, g x)) x).toLinearMap : E₀ →ₗ[𝕜] E × E') =
      (mfderiv I₀ 𝓘(𝕜, E) f x).toLinearMap.prod (mfderiv I₀ 𝓘(𝕜, E') g x).toLinearMap := by
  rw [modelWithCornersSelf_prod]
  exact LinearMap.ext fun v ↦ hf.mfderiv_prodMk_apply hg v
