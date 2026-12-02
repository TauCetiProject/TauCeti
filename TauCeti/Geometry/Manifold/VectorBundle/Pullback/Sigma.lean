/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Sections over a disjoint union and their pullbacks to the components

The disjoint union `Σ i, M i` of manifolds on a common model is charted by the charts of its
components, so a map out of it is `C^n` near `⟨i, x⟩` exactly when its restriction to `M i` is
(`TauCeti.contMDiffAt_sigma_iff`). For a section `σ` of a fibre bundle `V` over `Σ i, M i`, the
restriction to `M i` is the pullback of `σ` along the inclusion `Sigma.mk i`, a section of the
pullback bundle `(Sigma.mk i) *ᵖ V`. So `σ` is `C^n` at `⟨i, x⟩` exactly when its pullback is
`C^n` at `x` (`TauCeti.contMDiffAt_section_sigma_iff_pullback`).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 F E H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  {V : (Σ i, M i) → Type*} [∀ x, Nonempty (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {n : ℕ∞ω}

/-- A section `σ` of a bundle `V` over a disjoint union `Σ i, M i` is `C^n` at `⟨i, x⟩` exactly
when its pullback along the inclusion `Sigma.mk i` of the component `M i`, a section of the
pullback bundle, is `C^n` at `x`. -/
theorem contMDiffAt_section_sigma_iff_pullback {i : ι} {x : M i} {σ : ∀ y, V y} :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) ⟨i, x⟩ ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun z ↦ (TotalSpace.mk' F z (σ ⟨i, z⟩) :
        TotalSpace F ((ContinuousMap.sigmaMk i : M i → Σ i, M i) *ᵖ V))) x := by
  rw [contMDiffAt_sigma_iff, Bundle.Pullback.contMDiffAt_iff _
    ((contMDiff_sigmaMk (I := I) i).contMDiffAt)]
  -- `Pullback.lift` sends `⟨z, σ ⟨i, z⟩⟩` to `⟨⟨i, z⟩, σ ⟨i, z⟩⟩` by definition.
  exact (and_iff_right contMDiffAt_id).symm

end TauCeti
