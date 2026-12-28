/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# Precomposing alternating maps with a family of linear maps between bundles

Let `V₁ → B₁` and `V₂ → B₂` be vector bundles over possibly different bases, and let a parameter
`z` determine points `b₁ z`, `b₂ z`, an alternating map `α z` on the fibre `V₂ (b₂ z)` and a linear
map `L z : V₁ (b₁ z) → V₂ (b₂ z)`. If `α`, `b₁` and the coordinate expression of `L` are `C^n` in
`z`, so are the alternating maps `(α z) ∘ (L z)` on the fibres `V₁ (b₁ z)`
(`ContMDiffWithinAt.compContinuousLinearMap_bundle`, `ContMDiffAt.compContinuousLinearMap_bundle`).
Only at the analytic order `n = ω` is there a condition on the field: the factorial of the degree
must be nonzero in it.
-/

public section

open Bundle
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {ι : Type*} [Fintype ι] {E₁ H₁ B₁ E₂ H₂ B₂ EX HX X : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  [TopologicalSpace B₁] [ChartedSpace H₁ B₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  [TopologicalSpace B₂] [ChartedSpace H₂ B₂]
  [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX] {IX : ModelWithCorners 𝕜 EX HX}
  [TopologicalSpace X] [ChartedSpace HX X]
  {V₁ : B₁ → Type*} {V₂ : B₂ → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {n : ℕ∞ω} {b₁ : X → B₁} {b₂ : X → B₂} {α : ∀ z, V₂ (b₂ z) [⋀^ι]→L[𝕜] F₃}
  {L : ∀ z, V₁ (b₁ z) →L[𝕜] V₂ (b₂ z)} {s : Set X} {z₀ : X}

/-- **Precomposing alternating maps with linear maps between bundles is smooth.** Let `α z` be an
alternating map on the fibre `V₂ (b₂ z)` with values in a fixed space, and `L z` a linear map
`V₁ (b₁ z) → V₂ (b₂ z)`, depending on a parameter `z`. If `α`, `b₁` and the coordinate expression of
`L` are `C^n` at `z₀` within `s`, so are the alternating maps `(α z) ∘ (L z)` on the fibres
`V₁ (b₁ z)`. Only the analytic order `n = ω` needs the factorial of the degree to be nonzero in the
field. -/
theorem ContMDiffWithinAt.compContinuousLinearMap_bundle
    (hα : ContMDiffWithinAt IX (I₂.prod 𝓘(𝕜, F₂ [⋀^ι]→L[𝕜] F₃)) n
      (fun z ↦ TotalSpace.mk' (F₂ [⋀^ι]→L[𝕜] F₃)
        (E := fun y ↦ V₂ y [⋀^ι]→L[𝕜] Trivial B₂ F₃ y) (b₂ z) (α z)) s z₀)
    (hb₁ : ContMDiffWithinAt IX I₁ n b₁ s z₀)
    (hL : ContMDiffWithinAt IX 𝓘(𝕜, F₁ →L[𝕜] F₂) n
      (fun z ↦ ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ (b₁ z₀) (b₁ z) (b₂ z₀) (b₂ z) (L z))
      s z₀)
    (hn : n = ω → ((Fintype.card ι).factorial : 𝕜) ≠ 0 := by
      intro h
      first | exact NeZero.ne _ | cases h) :
    ContMDiffWithinAt IX (I₁.prod 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₃)) n
      (fun z ↦ TotalSpace.mk' (F₁ [⋀^ι]→L[𝕜] F₃)
        (E := fun x ↦ V₁ x [⋀^ι]→L[𝕜] Trivial B₁ F₃ x) (b₁ z)
        ((α z).compContinuousLinearMap (L z))) s z₀ := by
  rw [contMDiffWithinAt_continuousAlternatingMap_bundle] at hα ⊢
  -- Where `b₂ z` lies in the base set, the coordinates of `(α z) ∘ (L z)` are those of `α z`
  -- composed with those of `L z`.
  have key (z : X) (hz : b₂ z ∈ (trivializationAt F₂ V₂ (b₂ z₀)).baseSet) :
      ContinuousAlternatingMap.inCoordinates F₁ F₃ (E₁ := V₁) (E₂ := Trivial B₁ F₃) (b₁ z₀) (b₁ z)
          (b₁ z₀) (b₁ z) ((α z).compContinuousLinearMap (L z)) =
        ContinuousAlternatingMap.compContinuousLinearMapCLM
          (ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ (b₁ z₀) (b₁ z) (b₂ z₀) (b₂ z) (L z))
          (ContinuousAlternatingMap.inCoordinates F₂ F₃ (E₁ := V₂) (E₂ := Trivial B₂ F₃) (b₂ z₀)
            (b₂ z) (b₂ z₀) (b₂ z) (α z)) := by
    have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
      (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) (V₁ := V₁) (V₂ := V₂) (V₃ := Trivial B₂ F₃)
      (x₀ := b₁ z₀) (y₀ := b₂ z₀) (z₀ := b₂ z₀) (z := b₂ z) (α z) (L z) hz
    ext v
    simpa only [ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization B₁ F₃ (trivializationAt F₃ (Trivial B₁ F₃) _),
      Bundle.Trivial.eq_trivialization B₂ F₃ (trivializationAt F₃ (Trivial B₂ F₃) _),
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_def,
      ContinuousLinearMap.id_apply] using congrArg (fun a ↦ a v) h
  have hz₀ := FiberBundle.mem_baseSet_trivializationAt F₂ V₂ (b₂ z₀)
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := 𝕜) (E := F₁) (F := F₂) (G := F₃) (ι := ι) n hn
  refine ⟨hb₁,
    ((hpre.comp_contMDiffWithinAt hL).clm_apply hα.2).congr_of_eventuallyEq ?_ (key z₀ hz₀)⟩
  filter_upwards [hα.1.continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt F₂ V₂ (b₂ z₀)).open_baseSet.mem_nhds hz₀)] with z hz using key z hz

/-- **Precomposing alternating maps with linear maps between bundles is smooth.** If the alternating
maps `α z` on the fibres `V₂ (b₂ z)`, the base points `b₁ z` and the coordinate expression of the
linear maps `L z : V₁ (b₁ z) → V₂ (b₂ z)` are `C^n` at `z₀`, so are the alternating maps
`(α z) ∘ (L z)` on the fibres `V₁ (b₁ z)`. Only the analytic order `n = ω` needs the factorial of
the degree to be nonzero in the field. -/
theorem ContMDiffAt.compContinuousLinearMap_bundle
    (hα : ContMDiffAt IX (I₂.prod 𝓘(𝕜, F₂ [⋀^ι]→L[𝕜] F₃)) n
      (fun z ↦ TotalSpace.mk' (F₂ [⋀^ι]→L[𝕜] F₃)
        (E := fun y ↦ V₂ y [⋀^ι]→L[𝕜] Trivial B₂ F₃ y) (b₂ z) (α z)) z₀)
    (hb₁ : ContMDiffAt IX I₁ n b₁ z₀)
    (hL : ContMDiffAt IX 𝓘(𝕜, F₁ →L[𝕜] F₂) n
      (fun z ↦ ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ (b₁ z₀) (b₁ z) (b₂ z₀) (b₂ z) (L z))
      z₀)
    (hn : n = ω → ((Fintype.card ι).factorial : 𝕜) ≠ 0 := by
      intro h
      first | exact NeZero.ne _ | cases h) :
    ContMDiffAt IX (I₁.prod 𝓘(𝕜, F₁ [⋀^ι]→L[𝕜] F₃)) n
      (fun z ↦ TotalSpace.mk' (F₁ [⋀^ι]→L[𝕜] F₃)
        (E := fun x ↦ V₁ x [⋀^ι]→L[𝕜] Trivial B₁ F₃ x) (b₁ z)
        ((α z).compContinuousLinearMap (L z))) z₀ :=
  ContMDiffWithinAt.compContinuousLinearMap_bundle hα hb₁ hL hn
