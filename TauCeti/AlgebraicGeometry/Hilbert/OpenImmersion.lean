/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.SupportLocus

import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension

/-!
# Open charts of the Hilbert functor

An open subscheme of a separated scheme gives an injective chart of the Hilbert functor.
Over an open of the base, its image consists of the families supported in the chosen
open of the source.

## References

* The Stacks Project, Lemma 44.2.1 (Tag 0B95).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V)

private def openChartMap (W : Over V.toScheme) :
    pullback W.hom (f.resLE V U h) ⟶ pullback ((Over.map V.ι).obj W).hom f :=
  pullback.map _ _ _ _ (𝟙 _) U.ι V.ι (by simp) (by simp [Scheme.Hom.resLE_comp_ι])

private lemma openChartMap_fst (W : Over V.toScheme) :
    openChartMap f h W ≫ pullback.fst ((Over.map V.ι).obj W).hom f =
      pullback.fst W.hom (f.resLE V U h) := by
  simp [openChartMap, pullback.map]

private lemma openChartMap_snd (W : Over V.toScheme) :
    openChartMap f h W ≫ pullback.snd ((Over.map V.ι).obj W).hom f =
      pullback.snd W.hom (f.resLE V U h) ≫ U.ι := by
  simp [openChartMap, pullback.map]

private lemma isPullback_openChartMap (W : Over V.toScheme) :
    IsPullback (pullback.snd W.hom (f.resLE V U h)) (openChartMap f h W) U.ι
      (pullback.snd ((Over.map V.ι).obj W).hom f) := by
  have H : IsPullback (pullback.fst W.hom (f.resLE V U h))
      (pullback.snd W.hom (f.resLE V U h)) (W.hom ≫ V.ι) (U.ι ≫ f) := by
    rw [← Scheme.Hom.resLE_comp_ι f h, ← Category.comp_id (pullback.fst W.hom _)]
    exact (IsPullback.of_hasPullback W.hom (f.resLE V U h)).paste_horiz
      (IsPullback.of_horiz_isIso_mono ⟨by simp⟩)
  rw [← openChartMap_fst f h W] at H
  exact (IsPullback.of_right H (openChartMap_snd f h W)
    (IsPullback.of_hasPullback ((Over.map V.ι).obj W).hom f)).flip

private instance (W : Over V.toScheme) : IsOpenImmersion (openChartMap f h W) :=
  MorphismProperty.of_isPullback (isPullback_openChartMap f h W) inferInstance

private lemma range_openChartMap (W : Over V.toScheme) :
    Set.range (openChartMap f h W) =
      pullback.snd ((Over.map V.ι).obj W).hom f ⁻¹' (U : Set X) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, openChartMap_snd,
      Scheme.Hom.comp_apply, ← Scheme.Opens.range_ι U]
    exact ⟨_, rfl⟩
  · intro hz
    rw [Set.mem_preimage, ← Scheme.Opens.range_ι U] at hz
    obtain ⟨u, hu⟩ := hz
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (isPullback_openChartMap f h W) u z hu
    exact ⟨y, hy⟩

private lemma isPullback_openChartMap_naturality {W W' : Over V.toScheme} (a : W' ⟶ W) :
    IsPullback ((Over.pullback (f.resLE V U h)).map a).left (openChartMap f h W')
      (openChartMap f h W) ((Over.pullback f).map ((Over.map V.ι).map a)).left := by
  refine (IsPullback.of_bot ?_ ?_ (isPullback_openChartMap f h W).flip).flip
  · simpa only [Over.pullback_map_left, pullback.lift_snd] using
      (isPullback_openChartMap f h W').flip
  · apply pullback.hom_ext <;> simp [openChartMap, Over.pullback_map_left, pullback.map]

private lemma universallyClosed_openChartMap_comp
    {W : Over V.toScheme} (J : (pullback W.hom (f.resLE V U h)).IdealSheafData)
    [UniversallyClosed (J.subschemeι ≫ pullback.fst W.hom (f.resLE V U h))] :
    UniversallyClosed (J.subschemeι ≫ openChartMap f h W ≫
      pullback.fst ((Over.map V.ι).obj W).hom f) := by
  rw [openChartMap_fst]
  infer_instance

/-- A closed family on an open of the source, over an open of the base, is mapped to its
scheme-theoretic image in the ambient separated scheme. -/
def openChartι [IsSeparated f] (d : ℕ) :
    hilbertFunctor (f.resLE V U h) d ⟶ (Over.map V.ι).op ⋙ hilbertFunctor f d where
  app W := TypeCat.ofHom fun J ↦
    ⟨J.val.map (openChartMap f h W.unop), (mem_hilbertSubfunctor_obj_iff _ _).mpr (by
      let j := openChartMap f h W.unop
      let p := pullback.fst ((Over.map V.ι).obj W.unop).hom f
      have hJ := (mem_hilbertSubfunctor_obj_iff _ _).mp J.property
      have hDegree : J.val.IsFiniteLocallyFreeOfDegree (j ≫ p) d :=
        (openChartMap_fst f h W.unop).symm ▸ hJ
      have := hDegree.isFinite
      have := hDegree.flat
      have := J.val.isClosedImmersion_subschemeι_comp_of_universallyClosed j p
      exact Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
        ⟨J.val.isFinite_map_subschemeι_comp_of_isClosedImmersion_comp j p,
          J.val.flat_map_subschemeι_comp_of_isClosedImmersion_comp j p,
          (J.val.finrank_map_subschemeι_comp_of_isClosedImmersion_comp j p).trans
            (Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mp hDegree).2.2⟩)⟩
  naturality W W' a := by
    ext J : 3
    apply Subtype.ext
    have hJ := (mem_hilbertSubfunctor_obj_iff _ _).mp J.property
    have := hJ.isFinite
    have := universallyClosed_openChartMap_comp f h J.val
    have := J.val.isClosedImmersion_subschemeι_comp_of_universallyClosed
      (openChartMap f h _) (pullback.fst _ f)
    exact (Scheme.IdealSheafData.comap_map_of_isPullback_of_isClosedImmersion_comp J.val _
      (isPullback_openChartMap_naturality f h a.unop)).symm

@[simp↓]
private lemma openChartι_app_val [IsSeparated f] (d : ℕ) {W : Over V.toScheme}
    (J : (hilbertFunctor (f.resLE V U h) d).obj (op W)) :
    Subtype.val (α := (pullback ((Over.map V.ι).obj W).hom f).IdealSheafData)
      ((openChartι f h d).app (op W) J) = J.val.map (openChartMap f h W) :=
  rfl

/-- The chart map of Hilbert functors is injective on families. -/
lemma openChartι_app_injective [IsSeparated f] (d : ℕ) (W : Over V.toScheme) :
    Function.Injective ((openChartι f h d).app (op W)) := by
  intro I J hij
  have hI := (mem_hilbertSubfunctor_obj_iff _ _).mp I.property
  have hJ := (mem_hilbertSubfunctor_obj_iff _ _).mp J.property
  have := hI.isFinite
  have := hJ.isFinite
  have := universallyClosed_openChartMap_comp f h I.val
  have := universallyClosed_openChartMap_comp f h J.val
  have := I.val.isClosedImmersion_subschemeι_comp_of_universallyClosed
    (openChartMap f h W) (pullback.fst _ f)
  have := J.val.isClosedImmersion_subschemeι_comp_of_universallyClosed
    (openChartMap f h W) (pullback.fst _ f)
  apply Subtype.ext
  have he := congrArg (fun K ↦ K.val.comap (openChartMap f h W)) hij
  simpa only [openChartι_app_val,
    Scheme.IdealSheafData.comap_map_of_isClosedImmersion_comp] using he

/-- A Hilbert family over the open of the base lies in the chart precisely when its support
lies in the inverse image of the chosen open of the source. -/
lemma mem_range_openChartι_app_iff [IsSeparated f] (d : ℕ) {W : Over V.toScheme}
    (I : (hilbertFunctor f d).obj (op ((Over.map V.ι).obj W))) :
    I ∈ Set.range ((openChartι f h d).app (op W)) ↔
      (I.val.support : Set _) ⊆ pullback.snd ((Over.map V.ι).obj W).hom f ⁻¹' (U : Set X) := by
  rw [← range_openChartMap f h W]
  constructor
  · rintro ⟨J, rfl⟩
    have hJ := (mem_hilbertSubfunctor_obj_iff _ _).mp J.property
    have := hJ.isFinite
    have := universallyClosed_openChartMap_comp f h J.val
    have := J.val.isClosedImmersion_subschemeι_comp_of_universallyClosed
      (openChartMap f h W) (pullback.fst _ f)
    rw [openChartι_app_val]
    exact J.val.support_map_subset_range_of_isClosedImmersion_comp (openChartMap f h W)
  · intro hI
    let j := openChartMap f h W
    let p := pullback.fst ((Over.map V.ι).obj W).hom f
    refine ⟨⟨I.val.comap j, (mem_hilbertSubfunctor_obj_iff _ _).mpr ?_⟩,
      Subtype.ext (I.val.map_comap_of_support_subset_range j hI)⟩
    have hDegree := (mem_hilbertSubfunctor_obj_iff _ _).mp I.property
    have := hDegree.isFinite
    have := hDegree.flat
    have hRestrict : (I.val.comap j).IsFiniteLocallyFreeOfDegree (j ≫ p) d := by
      refine Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
        ⟨I.val.isFinite_comap_subschemeι_comp_of_support_subset_range j hI p, ?_,
          (I.val.finrank_comap_subschemeι_comp_of_support_subset_range j p hI).trans
            (Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mp hDegree).2.2⟩
      rw [← I.val.comapSubschemeIso_hom_subschemeι_assoc j hI p]
      infer_instance
    exact openChartMap_fst f h W ▸ hRestrict

end TauCeti.AlgebraicGeometry.Hilbert
