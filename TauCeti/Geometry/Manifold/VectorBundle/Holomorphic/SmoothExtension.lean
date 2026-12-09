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
# Smooth cutoff extensions of holomorphic trivialization coordinates

A holomorphic coordinate function in a bundle trivialization, given on an open neighbourhood of a
compact set `K`, is realized near `K` by a globally real-smooth section with compact support in
that neighbourhood. This is how holomorphic germs, such as the leading coefficient of a positive
point twist, are lifted to global smooth sections.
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
  [FiberBundle F E] [VectorBundle ℂ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℂ)]

/-- A holomorphic coordinate function on an open neighbourhood `U` of a compact set `K` in a
bundle trivialization is realized near `K` by a real-smooth global section whose closed support
is compact and contained in `U`. This is the holomorphic case of
`Bundle.Trivialization.exists_contMDiffSection_snd_eventuallyEq`. -/
theorem _root_.Bundle.Trivialization.exists_contMDiffSection_snd_eventuallyEq_complex
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUt : U ⊆ t.baseSet)
    {g : X → F} (hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, F) ∞ g U) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (fun z ↦ (t ⟨z, s z⟩).2) =ᶠ[𝓝ˢ K] g := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ X›
  let : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
  have : ContMDiffVectorBundle ∞ F E 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ F E 𝓘(ℂ))
  have hgR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ g U := by
    simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ
  exact t.exists_contMDiffSection_snd_eventuallyEq hK hU hKU hUt hgR

end TauCeti
