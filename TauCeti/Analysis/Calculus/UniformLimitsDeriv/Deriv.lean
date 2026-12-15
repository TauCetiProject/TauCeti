/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.UniformLimitsDeriv

/-!
# Uniform limits of derivatives of functions of one variable on a convex set

On a convex set `D ⊆ 𝕜`, which need not be open, a locally uniform limit of derivatives within
`D` is the derivative within `D` of the pointwise limit
(`Convex.hasDerivWithinAt_of_tendstoLocallyUniformlyOn`). Here `𝕜` is `ℝ` or `ℂ`. This is the
one-variable form of `Convex.hasFDerivWithinAt_of_tendstoLocallyUniformlyOn`, and the version of
Mathlib's `hasDerivAt_of_tendstoLocallyUniformlyOn` that applies on closed intervals.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Uniform limits of derivatives on a convex subset of `𝕜`.** Let `f i` have derivative
`f' i τ` within a convex set `D ⊆ 𝕜` at every `τ ∈ D`, converge pointwise on `D` to `g`, and let
`f' i` converge locally uniformly on `D` to `g'`. Then `g` has derivative `g' t` within `D` at
every `t ∈ D`. Unlike `hasDerivAt_of_tendstoLocallyUniformlyOn`, `D` need not be open, so this
applies on closed intervals. -/
theorem _root_.Convex.hasDerivWithinAt_of_tendstoLocallyUniformlyOn {𝕜 ι V : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedSpace ℝ 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {D : Set 𝕜} (hD : Convex ℝ D) {l : Filter ι}
    [l.NeBot] {f f' : ι → 𝕜 → V} {g g' : 𝕜 → V} (hf' : TendstoLocallyUniformlyOn f' g' l D)
    (hf : ∀ i, ∀ τ ∈ D, HasDerivWithinAt (f i) (f' i τ) D τ)
    (hfg : ∀ τ ∈ D, Tendsto (fun i ↦ f i τ) l (𝓝 (g τ))) {t : 𝕜} (ht : t ∈ D) :
    HasDerivWithinAt g (g' t) D t := by
  -- Read the derivatives as linear maps `𝕜 →L[𝕜] V` through the isometry `v ↦ (τ ↦ τ • v)`.
  set L : V →L[𝕜] 𝕜 →L[𝕜] V :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := V)).toContinuousLinearMap
  simpa [L] using (hD.hasFDerivWithinAt_of_tendstoLocallyUniformlyOn (𝕜 := 𝕜)
    (f' := fun i τ ↦ L (f' i τ)) (g' := fun τ ↦ L (g' τ))
    (L.uniformContinuous.comp_tendstoLocallyUniformlyOn hf')
    (fun i τ hτ ↦ (hf i τ hτ).hasFDerivWithinAt) hfg ht).hasDerivWithinAt

end TauCeti
