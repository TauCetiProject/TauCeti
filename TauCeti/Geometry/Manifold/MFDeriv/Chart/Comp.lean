/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A map read in a chart of the maximal atlas

Let `ψ` be a chart of the maximal `C^n` atlas of a manifold `M'` modelled on `E'`, and `P` a
continuous linear map out of `E'`, for instance the projection onto a complement of the model
subspace of a slice chart, so that `P ∘ ψ` are normal coordinates of a submanifold. Composed with
a `C^n` map `F : N → M'`, the map `P ∘ ψ ∘ F` is `C^n` on the preimage of the source of `ψ`, with
derivative `P ∘ dψ ∘ dF`.

## Main results

* `TauCeti.contMDiffOn_and_hasMFDerivAt_chart_comp`: `P ∘ ψ ∘ F` is `C^n` on `F⁻¹ (source ψ)`,
  with derivative `P ∘ dψ ∘ dF`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
  {C : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C] {n : ℕ∞ω}

/-- **Normal coordinates along a map.** For a chart `ψ` of the maximal `C^n` atlas of `M'`, a
continuous linear map `P` and a `C^n` map `F : N → M'` with `n ≥ 1`, the map `P ∘ ψ ∘ F` is `C^n`
on the preimage of the source of `ψ`, with derivative `P ∘ dψ ∘ dF` at any point `z` of it. -/
theorem contMDiffOn_and_hasMFDerivAt_chart_comp {EN : Type*} [NormedAddCommGroup EN]
    [NormedSpace 𝕜 EN] {HN : Type*} [TopologicalSpace HN] {I : ModelWithCorners 𝕜 EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] (hn : 1 ≤ n) {F : N → M'}
    (hF : ContMDiff I 𝓘(𝕜, E') n F) {ψ : OpenPartialHomeomorph M' E'}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M') {z : N} (hzψ : F z ∈ ψ.source)
    (P : E' →L[𝕜] C) :
    ContMDiffOn I 𝓘(𝕜, C) n (fun w ↦ P (ψ (F w))) (F ⁻¹' ψ.source) ∧
      HasMFDerivAt I 𝓘(𝕜, C) (fun w ↦ P (ψ (F w))) z
        (P.comp ((mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ (F z)).comp (mfderiv I 𝓘(𝕜, E') F z))) :=
  ⟨P.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hψ).comp hF.contMDiffOn
      fun _ hw ↦ hw),
    P.hasMFDerivAt.comp z ((mdifferentiableAt_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le hn hψ) hzψ).hasMFDerivAt.comp z
      (hF.mdifferentiableAt (by positivity)).hasMFDerivAt)⟩

end TauCeti
