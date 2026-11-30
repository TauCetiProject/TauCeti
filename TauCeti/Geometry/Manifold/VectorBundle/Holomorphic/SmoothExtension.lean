/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars

/-!
# Smooth cutoff extensions of holomorphic sections

A local holomorphic section or trivialization coordinate has a globally real-smooth
representative with compact support in the prescribed open neighbourhood. The results
restrict scalars and use the real section extension and trivialization APIs.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {E : X → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [∀ z, Module ℝ (E z)]
  [∀ z, IsScalarTower ℝ ℂ (E z)] [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- A holomorphic section on an open neighbourhood of `x` has a real-smooth global realization
with compact support in that neighbourhood and the same germ at `x`. -/
theorem exists_contMDiffSection_eventuallyEq_of_contMDiffOn_complex {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) {σ : ∀ z, E z}
    (hσ : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ∞
      (fun z ↦ TotalSpace.mk' F z (σ z)) U) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (∀ᶠ z in 𝓝 x, s z = σ z) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ X›
  let : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
  have hσR : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞
      (fun z ↦ TotalSpace.mk' F z (σ z)) U := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars]
      using hσ.restrictScalars ℝ
  have hUn : U ∈ 𝓝ˢ ({x} : Set X) := by
    rw [nhdsSet_singleton]
    exact hU.mem_nhds hx
  obtain ⟨s, heq, hc, hsub⟩ :=
    ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset isCompact_singleton hUn hσR
  exact ⟨s, hc, hsub, by simpa only [nhdsSet_singleton] using heq⟩

variable [ContMDiffVectorBundle ∞ F E 𝓘(ℂ)]

/-- A holomorphic coordinate function in a bundle trivialization has a real-smooth
representative with compact support in the prescribed open set. -/
theorem _root_.Bundle.Trivialization.exists_contMDiffSection_snd_eventuallyEq_complex {x : X}
    {U : Set X} (t : Trivialization F (π F E)) [MemTrivializationAtlas t]
    (hU : IsOpen U) (hx : x ∈ U) (hUt : U ⊆ t.baseSet) {g : X → F}
    (hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, F) ∞ g U) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (∀ᶠ z in 𝓝 x, (t ⟨z, s z⟩).2 = g z) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ X›
  let : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
  have : ContMDiffVectorBundle ∞ F E 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ F E 𝓘(ℂ))
  have hgR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ g U := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  obtain ⟨s, hc, hsub, heq⟩ := t.exists_contMDiffSection_snd_eventuallyEq
    isCompact_singleton hU (singleton_subset_iff.2 hx) hUt hgR
  exact ⟨s, hc, hsub, by simpa only [nhdsSet_singleton, Filter.EventuallyEq] using heq⟩

end TauCeti
