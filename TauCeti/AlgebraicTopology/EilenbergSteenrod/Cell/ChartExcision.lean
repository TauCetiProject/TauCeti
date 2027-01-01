/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.AlgebraicTopology.EilenbergSteenrod
public import TauCeti.AlgebraicTopology.Singular.Excision

/-!
# Chart excision for homology pretheories

An open partial homeomorphism identifies relative groups at corresponding points.
This comparison is natural in morphisms of pretheories, without any exactness,
homotopy or dimension axiom.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace TopPair

/-- The subspace inclusion used in excision is excisive exactly when the closure
of the omitted set lies in the interior of the relative subspace. -/
theorem isExcisive_excisionMap_iff {X : TopCat.{u}} (U B : Set X) :
    IsExcisive (excisionMap U B) ↔ closure Uᶜ ⊆ interior B := by
  constructor
  · intro h
    simpa only [range_fst_excisionMap, range_ofSubset_map] using h.closure_range_fst_compl
  · intro h
    refine ⟨isEmbedding_fst_excisionMap U B, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨_, rfl⟩, ⟨Hom.snd (excisionMap U B) z, Hom.w_apply _ _⟩⟩
      · rintro ⟨⟨z, rfl⟩, hz⟩
        obtain ⟨a, rfl⟩ := mem_range_map_of_fst_excisionMap_mem U B z hz
        exact ⟨a, rfl⟩
    · rw [range_fst_excisionMap, range_ofSubset_map]
      exact h

/-- Excision restricts a punctured pair to every open neighborhood of its point. -/
theorem isExcisive_excisionMap_compl_singleton {X : TopCat.{u}} {U : Set X} {x : X}
    (hU : IsOpen U) (hc : IsClosed ({x} : Set X)) (hx : x ∈ U) :
    IsExcisive (excisionMap U {x}ᶜ) := by
  rw [isExcisive_excisionMap_iff, hU.isClosed_compl.closure_eq, hc.isOpen_compl.interior_eq]
  exact compl_subset_compl.mpr (singleton_subset_iff.mpr hx)

namespace HomologyPretheory

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  (H : HomologyPretheory.{u} C c) [H.HasExcisionIso]

/-- Restrict to the source of a chart by excision, transport along the chart,
then include its target by excision. -/
def chartIso (i : ι) (e : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ e.source)
    (hM : x ∈ e.source → IsExcisive (excisionMap (X := TopCat.of M) e.source {x}ᶜ) := by
      intro hp
      apply isExcisive_excisionMap_compl_singleton
      · exact OpenPartialHomeomorph.open_source _
      · exact isClosed_singleton
      · exact hp)
    (hN : e x ∈ e.target → IsExcisive (excisionMap (X := TopCat.of N) e.target {e x}ᶜ) := by
      intro hp
      apply isExcisive_excisionMap_compl_singleton
      · exact OpenPartialHomeomorph.open_target _
      · exact isClosed_singleton
      · exact hp) :
    (H.Hₚ i).obj (ofSubset ({x}ᶜ : Set (TopCat.of M))) ≅
      (H.Hₚ i).obj (ofSubset ({e x}ᶜ : Set (TopCat.of N))) :=
  haveI := hM hx
  haveI := hN (e.map_source hx)
  (asIso ((H.Hₚ i).map (excisionMap (X := TopCat.of M) e.source {x}ᶜ))).symm ≪≫
    (H.Hₚ i).mapIso (ofSubsetIso
      (X := TopCat.of e.source) (Y := TopCat.of e.target) e.toHomeomorphSourceTarget
      (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {e x}ᶜ)
      fun z ↦ (e.injOn.eq_iff z.property hx).not.symm) ≪≫
    asIso ((H.Hₚ i).map (excisionMap (X := TopCat.of N) e.target {e x}ᶜ))

variable {H} {K : HomologyPretheory.{u} C c} [K.HasExcisionIso]

/-- Comparison maps of homology pretheories commute with chart excision. -/
@[reassoc]
theorem Hom.chartIso_hom_naturality (f : H ⟶ K) (i : ι) (e : OpenPartialHomeomorph M N)
    {x : M} (hx : x ∈ e.source)
    (hM : x ∈ e.source → IsExcisive (excisionMap (X := TopCat.of M) e.source {x}ᶜ) := by
      intro hp
      apply isExcisive_excisionMap_compl_singleton
      · exact OpenPartialHomeomorph.open_source _
      · exact isClosed_singleton
      · exact hp)
    (hN : e x ∈ e.target → IsExcisive (excisionMap (X := TopCat.of N) e.target {e x}ᶜ) := by
      intro hp
      apply isExcisive_excisionMap_compl_singleton
      · exact OpenPartialHomeomorph.open_target _
      · exact isClosed_singleton
      · exact hp) :
    (H.chartIso i e hx hM hN).hom ≫ (f.homₚ i).app _ =
      (f.homₚ i).app _ ≫ (K.chartIso i e hx hM hN).hom := by
  simp only [chartIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.mapIso_hom,
    Category.assoc]
  rw [IsIso.inv_comp_eq, (f.homₚ i).naturality_assoc, (f.homₚ i).naturality,
    (f.homₚ i).naturality_assoc, IsIso.hom_inv_id_assoc]

end HomologyPretheory
end TopPair
end
end
