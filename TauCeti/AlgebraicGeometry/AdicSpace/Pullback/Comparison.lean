/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Chart

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
import TauCeti.RingTheory.Huber.TensorProduct.Map.Pair
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Cancel
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp

/-!
# Comparing fibre products of adic spaces

Let `a : U ⟶ Y`, `b : V ⟶ Y` and `g : Y ⟶ Z` be morphisms of adic spaces. Suppose both fibre
products exist, `a ≫ g` is adic, `U` is locally stably sheafy and `b ≫ g` is locally of weakly
finite type.

## Main results

* `TauCeti.AdicSpace.isEmbedding_mapDesc`: the comparison `U ×_Y V ⟶ U ×_Z V` is a topological
  embedding on points.

## Implementation notes

On compatible charts the map of completed tensor products has dense range because its image
contains the algebraic tensors. Open rectangles in the target pull back to the corresponding
rectangles in the source, so these chart embeddings give the global embedding.

## References

* `TauCeti.AdicSpace.exists_openImmersion_sq_over_rationalLocalization_of_chartLocally_comp`
  supplies compatible charts for `b` and `g`.
* `TauCeti.AdicSpace.restrictInfIsoCompletedTensor` identifies the rectangles.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber

universe u

variable {U V Y Z : AdicSpace.{u}} {g : Y ⟶ Z}

section ComparisonCharts

open PreAdicSpace.CompleteAffinoidOpen

/-- Find a stably sheafy chart of the first leg over a prescribed chart of the base. -/
private theorem exists_comparison_chart_left {a : U ⟶ Y}
    (hU : U.IsLocallyStablySheafy) (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
    (x : U.obj) (hx : a.hom.base x ∈ Set.range CY.hom.base) :
    ∃ (CU : PreAdicSpace.CompleteAffinoidOpen U.obj) (φ : Pair.Hom CY.pair CU.pair),
      x ∈ Set.range CU.hom.base ∧ IsStablySheafyRing.{u, u} CU.Ring ∧
        CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨C, c, hc⟩ := exists_mem_range_hom_base U.property.isLocallyAffinoid U.property.isSheafy x
  obtain ⟨T, s, hT, -, c', ψ, hc', hs⟩ := exists_ofRationalLocalization_lift
    C.pairOfDefinition C.le_plus C.isSheaf C.hom CY a.hom (a₀ := c) (d₀ := y)
    (by rw [PreAdicSpace.comp_base_apply, hc, hy])
  let D := C.rationalLocalization T s hT
  obtain ⟨S, t, hS, hx', hB⟩ := hU.exists_rationalLocalization_isStablySheafyRing D
    (x := x) ⟨c', hc'.trans hc⟩
  let CU := D.rationalLocalization S t hS
  let φ := (D.rationalLocalizationHom S t hS).comp ψ
  have h : CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom := by
    rw [CY.pairComap_comp D _ ψ _, Category.assoc, hs, pairComap_rationalLocalizationHom,
      ← ofRationalLocalization_hom_assoc]
  exact ⟨CU, φ, hx', hB, h⟩

/-- At a point of the second source, choose compatible charts for both maps so that the
composite still has topologically finite type on rings. -/
private theorem exists_comparison_chart_right {b : V ⟶ Y}
    (hbg : LocallyOfWeaklyFiniteType (b ≫ g)) (v : V.obj) :
    ∃ (CZ : PreAdicSpace.CompleteAffinoidOpen Z.obj) (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
      (CV : PreAdicSpace.CompleteAffinoidOpen V.obj) (α : Pair.Hom CZ.pair CY.pair)
      (ψ : Pair.Hom CY.pair CV.pair),
      b.hom.base v ∈ Set.range CY.hom.base ∧ v ∈ Set.range CV.hom.base ∧
      CZ.pairComap CY α ≫ CZ.hom = CY.hom ≫ g.hom ∧
      CY.pairComap CV ψ ≫ CY.hom = CV.hom ≫ b.hom ∧
      IsTopologicallyFiniteType (ψ.comp α).toRingHom := by
  obtain ⟨D, y, hy⟩ := exists_mem_range_hom_base Y.property.isLocallyAffinoid
    Y.property.isSheafy (b.hom.base v)
  obtain ⟨T, s, hT, _, CZ, CV, α, ψ, y', v', hy', hv', hg, hb, hψ⟩ :=
    exists_openImmersion_sq_over_rationalLocalization_of_chartLocally_comp
      (Q := fun φ ↦ IsTopologicallyFiniteType φ.toRingHom) (f := b) (g := g)
      (fun hα hβ ↦ by rw [Pair.Hom.toRingHom_comp]; exact hβ.comp hα)
      (fun C T s hT ↦ (isTopologicallyFiniteType_toRationalLocalizationHom
        C.pairOfDefinition C.le_plus C.isSheaf C.hom T s hT).isTopologicallyFiniteType_toRingHom)
      (fun h ↦ Pair.Hom.isTopologicallyFiniteType_toRingHom_of_comp h)
      ((locallyOfWeaklyFiniteType_iff_chartLocally (b ≫ g)).mp hbg) D v hy
  exact ⟨CZ, D.rationalLocalization T s hT, CV, α, ψ, ⟨y', hy'⟩, ⟨v', hv'⟩, hg, hb, hψ⟩

/-- The comparison on complete affinoid charts is an embedding. The two identity maps
on the factors send the algebraic tensors onto the algebraic tensors over the larger base. -/
private theorem isEmbedding_comparison_tensor
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [TopologicalSpace R] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalRing R] [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
    [IsHuberRing B] [IsHuberRing C] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra A C]
    [IsAdicHom (algebraMap R B)] [IsAdicHom (algebraMap R C)]
    [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
    (S : Pair B) (T : Pair C) (α : R →+* A)
    (hB : (Pair.Hom.id S).toRingHom.comp (algebraMap R B) = (algebraMap A B).comp α)
    (hC : (Pair.Hom.id T).toRingHom.comp (algebraMap R C) = (algebraMap A C).comp α)
    (hR : IsSheafyForEveryPresentation (S.completedTensor R T).plus)
    (hA : IsSheafyForEveryPresentation (S.completedTensor A T).plus) :
    IsEmbedding (comapOfPair hR hA
      (Pair.completedTensor.map α (Pair.Hom.id S) (Pair.Hom.id T) hB hC)).hom.base := by
  let F := Pair.completedTensor.map α (Pair.Hom.id S) (Pair.Hom.id T) hB hC
  have hd : DenseRange F.toRingHom := by
    refine Dense.mono ?_ (CompletedTensor.denseRange_toCompletion A B C)
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      exact ⟨CompletedTensor.inl R B C b * CompletedTensor.inr R B C c, by simp [F]⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx', hy', map_add]⟩
  have he := (F.isInducing_spaComap_of_denseRange hd).isEmbedding
  have h : ⇑(comapOfPair hR hA F).hom.base =
      (ofPairHomeomorph _ hR).symm ∘ F.spaComap ∘ ofPairHomeomorph _ hA := by
    funext x
    exact (Homeomorph.eq_symm_apply _).mpr (ofPairHomeomorph_comapOfPair_apply hR hA F x)
  rw [h]
  exact (ofPairHomeomorph _ hR).symm.isEmbedding.comp (he.comp (ofPairHomeomorph _ hA).isEmbedding)

/-- A completed tensor chart maps into the fibre product as the open rectangle over the two
factor charts. Record both projections to compare the same rectangle over two different bases. -/
private theorem exists_comparison_rectangle {a : U ⟶ Y} {b : V ⟶ Y} [HasPullback a b]
    (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
    (CU : PreAdicSpace.CompleteAffinoidOpen U.obj) (CV : PreAdicSpace.CompleteAffinoidOpen V.obj)
    [Algebra CY.Ring CU.Ring] [Algebra CY.Ring CV.Ring]
    [IsAdicHom (algebraMap CY.Ring CU.Ring)] [IsAdicHom (algebraMap CY.Ring CV.Ring)]
    (φ : Pair.Hom CY.pair CU.pair) (ψ : Pair.Hom CY.pair CV.pair)
    (hφ : φ.toRingHom = algebraMap CY.Ring CU.Ring)
    (hψ : ψ.toRingHom = algebraMap CY.Ring CV.Ring)
    (ha : CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom)
    (hb : CY.pairComap CV ψ ≫ CY.hom = CV.hom ≫ b.hom)
    (hs : IsSheafyForEveryPresentation (CU.pair.completedTensor CY.Ring CV.pair).plus) :
    ∃ i : ofPair (CU.pair.completedTensor CY.Ring CV.pair) hs ⟶ pullback a b,
      IsEmbedding i.hom.base ∧
      Set.range i.hom.base = (pullback.fst a b).hom.base ⁻¹' Set.range CU.hom.base ∩
        (pullback.snd a b).hom.base ⁻¹' Set.range CV.hom.base ∧
      i ≫ pullback.fst a b = comapOfPair CU.isSheafyForEveryPresentation hs
        (Pair.completedTensor.inl CY.Ring CU.pair CV.pair) ≫
          (exists_restrict_iso_ofPair CU).choose.inv ≫ U.ofRestrict _ ∧
      i ≫ pullback.snd a b = comapOfPair CV.isSheafyForEveryPresentation hs
        (Pair.completedTensor.inr CY.Ring CU.pair CV.pair) ≫
          (exists_restrict_iso_ofPair CV).choose.inv ≫ V.ofRestrict _ := by
  let I : Opens U.obj := ⟨Set.range CU.hom.base, CU.hom.isOpenEmbedding.isOpen_range⟩
  let J : Opens V.obj := ⟨Set.range CV.hom.base, CV.hom.isOpenEmbedding.isOpen_range⟩
  let O := (Opens.map (pullback.fst a b).hom.base).obj I ⊓
    (Opens.map (pullback.snd a b).hom.base).obj J
  have hU := inv_ofRestrict_comp_eq_comapOfPair CU CY φ ha
    (exists_restrict_iso_ofPair CU).choose_spec (exists_restrict_iso_ofPair CY).choose_spec
  have hV := inv_ofRestrict_comp_eq_comapOfPair CV CY ψ hb
    (exists_restrict_iso_ofPair CV).choose_spec (exists_restrict_iso_ofPair CY).choose_spec
  let e := restrictInfIsoCompletedTensor (IsPullback.of_hasPullback a b) hs hφ hψ hU hV
  refine ⟨e.inv ≫ (pullback a b).ofRestrict O, ?_, ?_, ?_, ?_⟩
  · rw [comp_hom_base]
    exact ((pullback a b).ofRestrict O).hom.isOpenEmbedding.isEmbedding.comp
      (isHomeomorph_hom_base_of_isIso e.inv).isEmbedding
  · exact range_comp_ofRestrict_of_isIso e.inv
  · rw [Category.assoc, ← liftRestrict_ofRestrict (pullback.fst a b) (U := I) inf_le_left]
    exact restrictInfIsoCompletedTensor_inv_inl_assoc _ hs hφ hψ hU hV _
  · rw [Category.assoc, ← liftRestrict_ofRestrict (pullback.snd a b) (U := J) inf_le_right]
    exact restrictInfIsoCompletedTensor_inv_inr_assoc _ hs hφ hψ hU hV _

/-- Compare the two completed tensor charts on the same pair of source opens. -/
private theorem exists_embedding_comparison_rectangle {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)]
    (CZ : PreAdicSpace.CompleteAffinoidOpen Z.obj) (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
    (CU : PreAdicSpace.CompleteAffinoidOpen U.obj) (CV : PreAdicSpace.CompleteAffinoidOpen V.obj)
    (α : Pair.Hom CZ.pair CY.pair) (φ : Pair.Hom CY.pair CU.pair) (ψ : Pair.Hom CY.pair CV.pair)
    (hφ : IsAdicHom (φ.comp α).toRingHom) (hψ : IsTopologicallyFiniteType (ψ.comp α).toRingHom)
    (hU : IsStablySheafyRing.{u, u} CU.Ring)
    (ha : CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom)
    (hb : CY.pairComap CV ψ ≫ CY.hom = CV.hom ≫ b.hom)
    (hag : CZ.pairComap CU (φ.comp α) ≫ CZ.hom = CU.hom ≫ (a ≫ g).hom)
    (hbg : CZ.pairComap CV (ψ.comp α) ≫ CZ.hom = CV.hom ≫ (b ≫ g).hom) :
    ∃ (P : AdicSpace.{u}) (i : P ⟶ pullback a b),
      Set.range i.hom.base = (pullback.fst a b).hom.base ⁻¹' Set.range CU.hom.base ∩
        (pullback.snd a b).hom.base ⁻¹' Set.range CV.hom.base ∧
      IsEmbedding (i ≫ pullback.mapDesc a b g).hom.base := by
  -- Keep the four algebra structures local to this comparison of the two rectangles.
  let : Algebra CY.Ring CU.Ring := φ.toRingHom.toAlgebra
  let : Algebra CY.Ring CV.Ring := ψ.toRingHom.toAlgebra
  let : Algebra CZ.Ring CU.Ring := (φ.comp α).toRingHom.toAlgebra
  let : Algebra CZ.Ring CV.Ring := (ψ.comp α).toRingHom.toAlgebra
  have h₁ : IsAdicHom (algebraMap CY.Ring CU.Ring) := by
    rw [RingHom.algebraMap_toAlgebra]
    rw [Pair.Hom.toRingHom_comp] at hφ
    exact IsAdicHom.of_comp hφ α.continuous_toRingHom φ.continuous_toRingHom
  have h₂ : IsTopologicallyFiniteType (algebraMap CY.Ring CV.Ring) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Pair.Hom.isTopologicallyFiniteType_toRingHom_of_comp hψ
  have h₃ : IsAdicHom (algebraMap CZ.Ring CU.Ring) := by
    rwa [RingHom.algebraMap_toAlgebra]
  have h₄ : IsTopologicallyFiniteType (algebraMap CZ.Ring CV.Ring) := by
    rwa [RingHom.algebraMap_toAlgebra]
  have h₂' := h₂.isAdicHom
  have h₄' := h₄.isAdicHom
  have hA := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    CU.pair CV.pair hU h₂
  have hR := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    CU.pair CV.pair hU h₄
  obtain ⟨i, -, hi, hi₁, hi₂⟩ := exists_comparison_rectangle CY CU CV φ ψ
    (RingHom.algebraMap_toAlgebra _).symm (RingHom.algebraMap_toAlgebra _).symm ha hb hA
  obtain ⟨j, hj, -, hj₁, hj₂⟩ := exists_comparison_rectangle (a := a ≫ g) (b := b ≫ g)
    CZ CU CV (φ.comp α) (ψ.comp α) (RingHom.algebraMap_toAlgebra _).symm
    (RingHom.algebraMap_toAlgebra _).symm hag hbg hR
  let F := Pair.completedTensor.map α.toRingHom (Pair.Hom.id CU.pair) (Pair.Hom.id CV.pair)
    (by simp [RingHom.algebraMap_toAlgebra]) (by simp [RingHom.algebraMap_toAlgebra])
  have he : i ≫ pullback.mapDesc a b g = comapOfPair hR hA F ≫ j := by
    apply pullback.hom_ext
    · simp [pullback.mapDesc, pullback.map, hi₁, hj₁, ← comapOfPair_comp_assoc, F]
    · simp [pullback.mapDesc, pullback.map, hi₂, hj₂, ← comapOfPair_comp_assoc, F]
  refine ⟨_, i, hi, ?_⟩
  rw [he, comp_hom_base]
  exact hj.comp (isEmbedding_comparison_tensor CU.pair CV.pair α.toRingHom
    (by simp [RingHom.algebraMap_toAlgebra]) (by simp [RingHom.algebraMap_toAlgebra]) hR hA)

end ComparisonCharts

/-- Each source point has a target neighbourhood whose preimage is covered by one
completed tensor chart on which the comparison is an embedding. -/
private theorem exists_mapDesc_neighbourhood {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)]
    (hag : IsAdic (a ≫ g)) (hU : U.IsLocallyStablySheafy)
    (hbg : LocallyOfWeaklyFiniteType (b ≫ g)) (x : (pullback a b).obj) :
    ∃ (O : Opens (pullback (a ≫ g) (b ≫ g)).obj) (P : AdicSpace.{u}) (i : P ⟶ pullback a b),
      (pullback.mapDesc a b g).hom.base x ∈ O ∧
      (pullback.mapDesc a b g).hom.base ⁻¹' (O : Set _) ⊆ Set.range i.hom.base ∧
      IsEmbedding (i ≫ pullback.mapDesc a b g).hom.base := by
  -- Use the same charts for the two rectangles so that their projections agree.
  obtain ⟨CZ, CY, CV, α, ψ, hy, hv, hg, hb, hψ⟩ := exists_comparison_chart_right hbg
    ((pullback.snd a b).hom.base x)
  obtain ⟨CU, φ, hu, hB, ha⟩ := exists_comparison_chart_left (a := a) hU CY
    ((pullback.fst a b).hom.base x) (by
      rw [← comp_hom_base_apply, pullback.condition, comp_hom_base_apply]
      exact hy)
  have ha' : CZ.pairComap CU (φ.comp α) ≫ CZ.hom = CU.hom ≫ (a ≫ g).hom := by
    rw [CZ.pairComap_comp CY, Category.assoc, hg, reassoc_of% ha,
      ObjectProperty.FullSubcategory.comp_hom]
  have hb' : CZ.pairComap CV (ψ.comp α) ≫ CZ.hom = CV.hom ≫ (b ≫ g).hom := by
    rw [CZ.pairComap_comp CY, Category.assoc, hg, reassoc_of% hb,
      ObjectProperty.FullSubcategory.comp_hom]
  have hφ : IsAdicHom (φ.comp α).toRingHom := by
    apply (isAdic_comapOfPair_iff CZ.isSheafyForEveryPresentation
      CU.isSheafyForEveryPresentation (φ.comp α)).mp
    apply IsAdic.of_comp (g := (exists_restrict_iso_ofPair CZ).choose.inv ≫ Z.ofRestrict _)
    rw [← inv_ofRestrict_comp_eq_comapOfPair CU CZ (φ.comp α) ha'
      (exists_restrict_iso_ofPair CU).choose_spec (exists_restrict_iso_ofPair CZ).choose_spec]
    exact IsAdic.isMultiplicative.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (IsAdic.isMultiplicative.comp_mem _ _ (IsAdic.of_isOpenImmersion _) hag)
  obtain ⟨P, i, hi, he⟩ :=
    exists_embedding_comparison_rectangle CZ CY CU CV α φ ψ hφ hψ hB ha hb ha' hb'
  let I : Opens U.obj := ⟨Set.range CU.hom.base, CU.hom.isOpenEmbedding.isOpen_range⟩
  let J : Opens V.obj := ⟨Set.range CV.hom.base, CV.hom.isOpenEmbedding.isOpen_range⟩
  let O := (Opens.map (pullback.fst (a ≫ g) (b ≫ g)).hom.base).obj I ⊓
    (Opens.map (pullback.snd (a ≫ g) (b ≫ g)).hom.base).obj J
  have hO : (pullback.mapDesc a b g).hom.base ⁻¹' (O : Set _) = Set.range i.hom.base := by
    rw [hi]
    ext z
    simp only [O, Opens.coe_inf, Opens.map_coe, Set.mem_preimage, Set.mem_inter_iff,
      ← comp_hom_base_apply, pullback.mapDesc, pullback.map, pullback.lift_fst, pullback.lift_snd,
      Category.comp_id, I, J, Opens.coe_mk]
  refine ⟨O, P, i, ?_, hO.le, he⟩
  apply Set.mem_preimage.mp
  rw [hO, hi]
  exact ⟨hu, hv⟩

/-- Let `a : U ⟶ Y`, `b : V ⟶ Y` and `g : Y ⟶ Z` be maps of adic spaces. Suppose `a ≫ g`
is adic, `U` is locally stably sheafy and `b ≫ g` is locally of weakly finite type. If both
fibre products exist, the comparison `U ×_Y V ⟶ U ×_Z V` is a topological embedding on points. -/
theorem isEmbedding_mapDesc {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)]
    (hag : IsAdic (a ≫ g)) (hU : U.IsLocallyStablySheafy)
    (hbg : LocallyOfWeaklyFiniteType (b ≫ g)) : IsEmbedding (pullback.mapDesc a b g).hom.base := by
  choose O P i hO hi he using exists_mapDesc_neighbourhood hag hU hbg
  refine isEmbedding_of_iSup_eq_top_of_preimage_subset_range _
    (pullback.mapDesc a b g).hom.base.hom.continuous O ?_ (fun x ↦ ↥(P x).obj)
    (fun x ↦ (i x).hom.base) (fun x ↦ (i x).hom.base.hom.continuous) hi ?_
  · rintro _ ⟨x, rfl⟩
    exact Opens.mem_iSup.mpr ⟨x, hO x⟩
  · intro x
    rw [← comp_hom_base]
    exact he x

end TauCeti.AdicSpace
