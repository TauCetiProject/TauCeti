/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic

public import TauCeti.Geometry.Manifold.FiberBundle.Basic

/-!
# Pullbacks of smooth fibrewise maps

A smooth fibrewise map induces a smooth map of pullbacks along a smooth map of bases, by the
smooth universal property of the pullback total space.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.ManifoldTotalSpace

/-- Lifting a pulled-back fibrewise map agrees with the original map after lifting.
This equation needs no continuity or smoothness of either map. -/
theorem lift_comp_fiberwiseMap_pullback {B B' F F' : Type*} [TopologicalSpace B']
    {P Q : B → Type*} [TopologicalSpace (TotalSpace F P)]
    [TopologicalSpace (TotalSpace F' Q)] (f : B' → B) (φ : ∀ b, P b → Q b)
    (x : ManifoldTotalSpace F (f *ᵖ P)) :
    homeomorph F' Q (Pullback.lift f ((homeomorph F' (f *ᵖ Q)).symm
      (fiberwiseMap (F := F) (F' := F') (E := f *ᵖ P) (E' := f *ᵖ Q)
        (fun b ↦ φ (f b)) x))) =
      fiberwiseMap φ (homeomorph F P
        (Pullback.lift f ((homeomorph F (f *ᵖ P)).symm x))) := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (homeomorph F (f *ᵖ P)).surjective x
  -- Matching the pullback fibres with the original fibres at `f b` needs default transparency.
  erw [fiberwiseMap_homeomorph, Homeomorph.symm_apply_apply, Pullback.lift_mk,
    Homeomorph.symm_apply_apply, Pullback.lift_mk, fiberwiseMap_homeomorph]

variable {n : ℕ∞ω} {𝕜 B B' F F' : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B']
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners 𝕜 EF HF}
  [TopologicalSpace F] [ChartedSpace HF F]
  {EF' : Type*} [NormedAddCommGroup EF'] [NormedSpace 𝕜 EF']
  {HF' : Type*} [TopologicalSpace HF'] {IF' : ModelWithCorners 𝕜 EF' HF'}
  [TopologicalSpace F'] [ChartedSpace HF' F']
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace F P)] [∀ b, TopologicalSpace (P b)] [FiberBundle F P]
  [∀ b, Nonempty (P b)]
  [TopologicalSpace (TotalSpace F' Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle F' Q]
  [∀ b, Nonempty (Q b)]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- Pullback along a smooth base map preserves smoothness of fibrewise maps. -/
theorem contMDiff_fiberwiseMap_pullback (f : K) (hf : ContMDiff IB' IB n f)
    {φ : ∀ b, P b → Q b}
    (hφ : ContMDiff (IB.prod IF) (IB.prod IF') n
      (fiberwiseMap (F := F) (F' := F') φ)) :
    ContMDiff (IB'.prod IF) (IB'.prod IF') n
      (fiberwiseMap (F := F) (F' := F')
        (E := (f : B' → B) *ᵖ P) (E' := (f : B' → B) *ᵖ Q)
        fun b ↦ φ (f b)) := by
  let q : ManifoldTotalSpace F ((f : B' → B) *ᵖ P) → TotalSpace F' ((f : B' → B) *ᵖ Q) :=
    fun x ↦ (homeomorph F' ((f : B' → B) *ᵖ Q)).symm
      (fiberwiseMap (F := F) (F' := F')
        (E := (f : B' → B) *ᵖ P) (E' := (f : B' → B) *ᵖ Q) (fun b ↦ φ (f b)) x)
  have h : ContMDiff (IB'.prod IF) (IB'.prod IF') n
      (fun x ↦ homeomorph F' ((f : B' → B) *ᵖ Q) (q x)) := by
    refine (contMDiff_pullback_iff f hf).2 ⟨?_, ?_⟩
    · exact (contMDiff_proj n F ((f : B' → B) *ᵖ P) IB' IF).congr fun x ↦ by
        dsimp only [q]
        -- The computation lemma matches the fibre map after unfolding the pullback alias.
        erw [homeomorph_symm_fiberwiseMap]
    · exact (hφ.comp (contMDiff_pullbackLift (E := P) n IF f hf)).congr fun x ↦
        lift_comp_fiberwiseMap_pullback (F := F) (F' := F') (f : B' → B) φ x
  simpa only [q, Homeomorph.apply_symm_apply] using h

end TauCeti.ManifoldTotalSpace
