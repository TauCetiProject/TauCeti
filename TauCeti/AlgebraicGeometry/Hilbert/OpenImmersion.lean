/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Support.Locus

public import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension

/-!
# Open charts of the Hilbert functor

For a separated morphism `f : X ⟶ S`, an open subscheme of `X` over an open of `S`
gives an injective chart of the Hilbert functor. Its image consists of the families
supported in the chosen open of the source.

## References

* The Stacks Project, proof of Proposition 44.2.6 (Tag 0B9A), including its identification of
  the open chart with the subfunctor of families supported in the open.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Hom
  TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {U : X.Opens}

section ChartLocus

variable (V U) {d : ℕ}

/-- The locus where the test point lies over the base open and its family is supported in the
source open. -/
def chartLocus (T : Over S) (x : (hilbertFunctor f d).obj (op T)) : T.left.Opens :=
  have := isFinite_hilbertFunctor_subschemeι_comp f d x
  T.hom ⁻¹ᵁ V ⊓ x.val.supportContainmentLocus (pullback.fst T.hom f)
    (pullback.snd T.hom f ⁻¹ᵁ U)

/-- At a point of the chart locus, every point of the family over it lies in the source open. -/
@[simp]
lemma mem_chartLocus (T : Over S) (x : (hilbertFunctor f d).obj (op T)) (t : T.left) :
    t ∈ chartLocus f V U T x ↔ T.hom t ∈ V ∧ ∀ z ∈ x.val.support,
      pullback.fst T.hom f z = t → pullback.snd T.hom f z ∈ U := by
  have := isFinite_hilbertFunctor_subschemeι_comp f d x
  exact and_congr_right fun _ ↦ x.val.mem_supportContainmentLocus_iff _ _ _

/-- A test morphism lands in the chart locus precisely when its base and the pulled-back support
lie in their respective opens. -/
lemma range_subset_chartLocus_iff {T W : Over S}
    (x : (hilbertFunctor f d).obj (op T)) (a : W ⟶ T) :
    Set.range a.left ⊆ chartLocus f V U T x ↔
      Set.range W.hom ⊆ (V : Set S) ∧
        (((hilbertFunctor f d).map a.op x).val.support : Set _) ⊆
          pullback.snd W.hom f ⁻¹' (U : Set X) := by
  have := isFinite_hilbertFunctor_subschemeι_comp f d x
  rw [chartLocus, Opens.coe_inf, Set.subset_inter_iff, hilbertFunctor_map_val]
  apply and_congr
  · simp only [Set.range_subset_iff, Scheme.Hom.coe_preimage, Set.mem_preimage,
      ← Scheme.Hom.comp_apply, Over.w a]
  · have hSnd : ((Over.pullback f).map a).left ≫ pullback.snd T.hom f =
        pullback.snd W.hom f := by simp [Over.pullback_map_left]
    have hPreimage : ((Over.pullback f).map a).left ⁻¹'
        (pullback.snd T.hom f ⁻¹ᵁ U : Set ↥(pullback T.hom f)) =
          pullback.snd W.hom f ⁻¹' (U : Set X) := by
      ext z
      simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply, hSnd]
    rw [← hPreimage]
    exact x.val.range_subset_supportContainmentLocus_iff _ (pullback.snd T.hom f ⁻¹ᵁ U)
      (Over.isPullback_pullback_map_left f a)

end ChartLocus

variable (h : U ≤ f ⁻¹ᵁ V)

private lemma isClosedImmersion_subschemeι_openChartMap_comp [IsSeparated f] (d : ℕ)
    {W : Over V.toScheme} (J : (hilbertFunctor (f.resLE V U h) d).obj (op W)) :
    IsClosedImmersion (J.val.subschemeι ≫ resLEPullbackMap f h W) := by
  have := isFinite_hilbertFunctor_subschemeι_comp (f.resLE V U h) d J
  have : UniversallyClosed (J.val.subschemeι ≫ resLEPullbackMap f h W ≫
      pullback.fst (W.hom ≫ V.ι) f) := by
    rw [resLEPullbackMap_fst]
    infer_instance
  exact J.val.isClosedImmersion_subschemeι_comp_of_universallyClosed
    (resLEPullbackMap f h W) (pullback.fst _ f)

private def openChartApp [IsSeparated f] (d : ℕ) (W : (Over V.toScheme)ᵒᵖ) :
    (hilbertFunctor (f.resLE V U h) d).obj W ⟶
      (hilbertFunctor f d).obj (op ((Over.map V.ι).obj W.unop)) :=
  TypeCat.ofHom fun J ↦
    ⟨J.val.map (resLEPullbackMap f h W.unop), (mem_hilbertSubfunctor_obj_iff _ _).mpr (by
      let j := resLEPullbackMap f h W.unop
      let p := pullback.fst (W.unop.hom ≫ V.ι) f
      have hJ := (mem_hilbertSubfunctor_obj_iff _ _).mp J.property
      have hDegree : J.val.IsFiniteLocallyFreeOfDegree (j ≫ p) d :=
        (resLEPullbackMap_fst f h W.unop).symm ▸ hJ
      have := hDegree.isFinite
      have := hDegree.flat
      have := isClosedImmersion_subschemeι_openChartMap_comp f h d J
      exact Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
        ⟨J.val.isFinite_map_subschemeι_comp_of_isClosedImmersion_comp j p,
          J.val.flat_map_subschemeι_comp_of_isClosedImmersion_comp j p,
          (J.val.finrank_map_subschemeι_comp_of_isClosedImmersion_comp j p).trans
            (Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mp hDegree).2.2⟩)⟩

private lemma openChartApp_val [IsSeparated f] (d : ℕ) (W : (Over V.toScheme)ᵒᵖ)
    (J : (hilbertFunctor (f.resLE V U h) d).obj W) :
    (openChartApp f h d W J).val = J.val.map (resLEPullbackMap f h W.unop) :=
  (rfl)

/-- For a separated morphism, this chart sends a finite locally free degree-`d` family on an
open of the source to its scheme-theoretic image in the ambient source after base change to the
test scheme. -/
def openChartι [IsSeparated f] (d : ℕ) :
    hilbertFunctor (f.resLE V U h) d ⟶ (Over.map V.ι).op ⋙ hilbertFunctor f d where
  app := openChartApp f h d
  naturality W W' a := by
    ext J : 3
    apply Subtype.ext
    have := isClosedImmersion_subschemeι_openChartMap_comp f h d J
    -- Expose the two Hilbert functor actions inside the composed maps of types.
    change (openChartApp f h d W' ((hilbertFunctor (f.resLE V U h) d).map a J)).val =
      ((hilbertFunctor f d).map ((Over.map V.ι).map a.unop).op (openChartApp f h d W J)).val
    simp only [openChartApp_val, hilbertFunctor_map_val]
    exact (Scheme.IdealSheafData.comap_map_of_isPullback_of_isClosedImmersion_comp J.val _
      (isPullback_resLEPullbackMap_naturality f h a.unop)).symm

/-- On families, the chart sends the ideal sheaf to its schematic image. -/
@[simp↓]
lemma openChartι_app_val [IsSeparated f] (d : ℕ) {W : Over V.toScheme}
    (J : (hilbertFunctor (f.resLE V U h) d).obj (op W)) :
    Subtype.val (α := (pullback ((Over.map V.ι).obj W).hom f).IdealSheafData)
      ((openChartι f h d).app (op W) J) = J.val.map (resLEPullbackMap f h W) :=
  openChartApp_val f h d (op W) J

/-- The chart map of Hilbert functors is injective on families. -/
lemma openChartι_app_injective [IsSeparated f] (d : ℕ) (W : Over V.toScheme) :
    Function.Injective ((openChartι f h d).app (op W)) := by
  intro I J hij
  have := isClosedImmersion_subschemeι_openChartMap_comp f h d I
  have := isClosedImmersion_subschemeι_openChartMap_comp f h d J
  apply Subtype.ext
  have he := congrArg (fun K ↦ K.val.comap (resLEPullbackMap f h W)) hij
  simpa only [openChartι_app_val,
    Scheme.IdealSheafData.comap_map_of_isClosedImmersion_comp] using he

/-- A Hilbert family over the open of the base lies in the chart precisely when its support
lies in the inverse image of the chosen open of the source. -/
lemma mem_range_openChartι_app_iff [IsSeparated f] (d : ℕ) {W : Over V.toScheme}
    (I : (hilbertFunctor f d).obj (op ((Over.map V.ι).obj W))) :
    I ∈ Set.range ((openChartι f h d).app (op W)) ↔
      (I.val.support : Set ↥(pullback ((Over.map V.ι).obj W).hom f)) ⊆
        pullback.snd (W.hom ≫ V.ι) f ⁻¹' (U : Set X) := by
  rw [← range_resLEPullbackMap f h W]
  constructor
  · rintro ⟨J, rfl⟩
    have := isClosedImmersion_subschemeι_openChartMap_comp f h d J
    rw [openChartι_app_val]
    exact J.val.support_map_subset_range_of_isClosedImmersion_comp (resLEPullbackMap f h W)
  · intro hI
    let j := resLEPullbackMap f h W
    let p := pullback.fst (W.hom ≫ V.ι) f
    refine ⟨⟨I.val.comap j, (mem_hilbertSubfunctor_obj_iff _ _).mpr ?_⟩,
      ?_⟩
    · have hDegree := (mem_hilbertSubfunctor_obj_iff _ _).mp I.property
      have : IsFinite (I.val.subschemeι ≫ p) := hDegree.isFinite
      have : Flat (I.val.subschemeι ≫ p) := hDegree.flat
      have hRestrict : (I.val.comap j).IsFiniteLocallyFreeOfDegree (j ≫ p) d := by
        refine Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
          ⟨I.val.isFinite_comap_subschemeι_comp_of_support_subset_range j hI p, ?_,
            (I.val.finrank_comap_subschemeι_comp_of_support_subset_range j p hI).trans
              (Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mp hDegree).2.2⟩
        rw [← I.val.comapSubschemeIso_hom_subschemeι_assoc j hI p]
        infer_instance
      exact resLEPullbackMap_fst f h W ▸ hRestrict
    · apply Subtype.ext
      rw [openChartι_app_val]
      exact I.val.map_comap_of_support_subset_range j hI

end TauCeti.AlgebraicGeometry.Hilbert
