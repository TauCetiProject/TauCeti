/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank.Coproduct
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Hilbert families on a disjoint union

A closed subscheme of a disjoint union of two schemes is determined by its restrictions to
the two summands. For a finite locally free closed family its degree is the pointwise sum of
the ranks of these restrictions.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y S : Scheme.{u}}

/-- The closed subscheme of the disjoint union with defining ideals `I` and `J` on the
respective summands. -/
def coprod (I : X.IdealSheafData) (J : Y.IdealSheafData) : (X ⨿ Y).IdealSheafData :=
  (Limits.coprod.map I.subschemeι J.subschemeι).ker

private theorem isClosedImmersion_coprod_map (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    IsClosedImmersion (Limits.coprod.map I.subschemeι J.subschemeι) :=
  IsZariskiLocalAtTarget.coprodMap (P := @IsClosedImmersion) _ _ inferInstance inferInstance

/-- Restriction of the coproduct ideal sheaf to the left summand. -/
@[simp]
theorem coprod_comap_inl (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    (I.coprod J).comap Limits.coprod.inl = I := by
  have := isClosedImmersion_coprod_map I J
  exact (ker_eq_comap_of_isPullback _ (isPullback_inl_inl_coprodMap _ _)).symm.trans
    I.ker_subschemeι

/-- Restriction of the coproduct ideal sheaf to the right summand. -/
@[simp]
theorem coprod_comap_inr (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    (I.coprod J).comap Limits.coprod.inr = J := by
  have := isClosedImmersion_coprod_map I J
  exact (ker_eq_comap_of_isPullback _ (isPullback_inr_inr_coprodMap _ _)).symm.trans
    J.ker_subschemeι

/-- The restrictions of an ideal sheaf to the summands reconstruct it. -/
@[simp]
theorem coprod_comap (K : (X ⨿ Y).IdealSheafData) :
    (K.comap Limits.coprod.inl).coprod (K.comap Limits.coprod.inr) = K := by
  apply ext_of_comap_openCover (coprodOpenCover.{_, 0} X Y)
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · exact coprod_comap_inl _ _
  · exact coprod_comap_inr _ _

/-- The closed subscheme defined by the coproduct ideal is the disjoint union of the
two closed subschemes. -/
def coprodSubschemeIso (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    I.subscheme ⨿ J.subscheme ≅ (I.coprod J).subscheme := by
  let m := Limits.coprod.map I.subschemeι J.subschemeι
  letI : IsClosedImmersion m := isClosedImmersion_coprod_map I J
  have h : (I.coprod J).subschemeι.ker = m.ker := (I.coprod J).ker_subschemeι
  letI := IsClosedImmersion.isIso_lift (I.coprod J).subschemeι m h
  exact asIso (IsClosedImmersion.lift (I.coprod J).subschemeι m h.le)

/-- The disjoint union comparison respects the closed immersions. -/
@[reassoc (attr := simp)]
theorem coprodSubschemeIso_hom_subschemeι (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    (I.coprodSubschemeIso J).hom ≫ (I.coprod J).subschemeι =
      Limits.coprod.map I.subschemeι J.subschemeι := by
  exact IsClosedImmersion.lift_fac _ _ _

private theorem coprodSubschemeIso_hom_comp (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (f : X ⟶ S) (g : Y ⟶ S) :
    (I.coprodSubschemeIso J).hom ≫ (I.coprod J).subschemeι ≫ Limits.coprod.desc f g =
      Limits.coprod.desc (I.subschemeι ≫ f) (J.subschemeι ≫ g) := by
  apply Limits.coprod.hom_ext <;> simp

private theorem isClosedImmersion_inl :
    IsClosedImmersion (Limits.coprod.inl : X ⟶ X ⨿ Y) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← (isCompl_range_inl_inr X Y).symm.compl_eq]
  exact (IsOpenImmersion.isOpen_range (Limits.coprod.inr : Y ⟶ X ⨿ Y)).isClosed_compl

private theorem isClosedImmersion_inr :
    IsClosedImmersion (Limits.coprod.inr : Y ⟶ X ⨿ Y) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← (isCompl_range_inl_inr X Y).compl_eq]
  exact (IsOpenImmersion.isOpen_range (Limits.coprod.inl : X ⟶ X ⨿ Y)).isClosed_compl

private theorem isFiniteLocallyFreeOfDegree_coprod_iff_aux
    (I : X.IdealSheafData) (J : Y.IdealSheafData) (f : X ⟶ S) (g : Y ⟶ S) (d : ℕ) :
    (I.coprod J).IsFiniteLocallyFreeOfDegree (Limits.coprod.desc f g) d ↔
      IsFinite (Limits.coprod.desc (I.subschemeι ≫ f) (J.subschemeι ≫ g)) ∧
      Flat (Limits.coprod.desc (I.subschemeι ≫ f) (J.subschemeι ≫ g)) ∧
      (Limits.coprod.desc (I.subschemeι ≫ f) (J.subschemeι ≫ g)).finrank = fun _ ↦ d := by
  rw [isFiniteLocallyFreeOfDegree_iff, ← coprodSubschemeIso_hom_comp I J f g]
  exact (Scheme.Hom.isFinite_flat_finrank_comp_left_iff_of_isIso
    (I.coprodSubschemeIso J).hom _ _).symm

/-- The coproduct ideal defines a finite locally free family of degree `d` exactly when
the component projections are finite and flat and their ranks sum to `d` at every point. -/
theorem isFiniteLocallyFreeOfDegree_coprod_iff
    (I : X.IdealSheafData) (J : Y.IdealSheafData) (f : X ⟶ S) (g : Y ⟶ S) (d : ℕ) :
    (I.coprod J).IsFiniteLocallyFreeOfDegree (Limits.coprod.desc f g) d ↔
      IsFinite (I.subschemeι ≫ f) ∧ Flat (I.subschemeι ≫ f) ∧
      IsFinite (J.subschemeι ≫ g) ∧ Flat (J.subschemeι ≫ g) ∧
      ∀ s, (I.subschemeι ≫ f).finrank s + (J.subschemeι ≫ g).finrank s = d := by
  rw [isFiniteLocallyFreeOfDegree_coprod_iff_aux]
  let p := I.subschemeι ≫ f
  let q := J.subschemeι ≫ g
  constructor
  · rintro ⟨hfinite, hflat, hrank⟩
    have : IsClosedImmersion (Limits.coprod.inl : I.subscheme ⟶ I.subscheme ⨿ J.subscheme) :=
      isClosedImmersion_inl
    have : IsClosedImmersion (Limits.coprod.inr : J.subscheme ⟶ I.subscheme ⨿ J.subscheme) :=
      isClosedImmersion_inr
    have hp : IsFinite p := by
      simpa only [Limits.coprod.inl_desc] using
        (inferInstance : IsFinite (Limits.coprod.inl ≫ Limits.coprod.desc p q))
    have hq : IsFinite q := by
      simpa only [Limits.coprod.inr_desc] using
        (inferInstance : IsFinite (Limits.coprod.inr ≫ Limits.coprod.desc p q))
    have hp' : Flat p := by
      simpa only [Limits.coprod.inl_desc] using
        (inferInstance : Flat (Limits.coprod.inl ≫ Limits.coprod.desc p q))
    have hq' : Flat q := by
      simpa only [Limits.coprod.inr_desc] using
        (inferInstance : Flat (Limits.coprod.inr ≫ Limits.coprod.desc p q))
    exact ⟨hp, hp', hq, hq', fun s ↦
      (Scheme.Hom.finrank_coprod_desc p q s).symm.trans (congrFun hrank s)⟩
  · rintro ⟨hp, hp', hq, hq', hrank⟩
    exact ⟨inferInstance, Scheme.Hom.flat_coprod_desc p q,
      funext fun s ↦ (Scheme.Hom.finrank_coprod_desc p q s).trans (hrank s)⟩

/-- Closed families of fixed degrees on the two summands form a closed family whose degree
is their sum. -/
theorem IsFiniteLocallyFreeOfDegree.coprod
    {I : X.IdealSheafData} {J : Y.IdealSheafData} {f : X ⟶ S} {g : Y ⟶ S} {m n : ℕ}
    (hI : I.IsFiniteLocallyFreeOfDegree f m) (hJ : J.IsFiniteLocallyFreeOfDegree g n) :
    (I.coprod J).IsFiniteLocallyFreeOfDegree (Limits.coprod.desc f g) (m + n) :=
  (isFiniteLocallyFreeOfDegree_coprod_iff I J f g _).mpr
    ⟨hI.isFinite, hI.flat, hJ.isFinite, hJ.flat, fun s ↦ by rw [hI.finrank, hJ.finrank]⟩

/-- A finite locally free closed family is determined by its restrictions to the summands.
The component ranks may vary with the point of the base. -/
theorem isFiniteLocallyFreeOfDegree_iff_comap_coprod
    (K : (X ⨿ Y).IdealSheafData) (f : X ⟶ S) (g : Y ⟶ S) (d : ℕ) :
    K.IsFiniteLocallyFreeOfDegree (Limits.coprod.desc f g) d ↔
      IsFinite ((K.comap Limits.coprod.inl).subschemeι ≫ f) ∧
      Flat ((K.comap Limits.coprod.inl).subschemeι ≫ f) ∧
      IsFinite ((K.comap Limits.coprod.inr).subschemeι ≫ g) ∧
      Flat ((K.comap Limits.coprod.inr).subschemeι ≫ g) ∧
      ∀ s, ((K.comap Limits.coprod.inl).subschemeι ≫ f).finrank s +
        ((K.comap Limits.coprod.inr).subschemeι ≫ g).finrank s = d := by
  simpa only [coprod_comap] using
    isFiniteLocallyFreeOfDegree_coprod_iff (K.comap Limits.coprod.inl)
      (K.comap Limits.coprod.inr) f g d

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.Hilbert

open _root_.AlgebraicGeometry Opposite
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y S T : Scheme.{u}}

private def pullbackSummand {A B : Scheme.{u}} (t : T ⟶ S)
    {p : A ⟶ S} {q : B ⟶ S} (i : A ⟶ B) (hi : i ≫ q = p) :
    pullback t p ⟶ pullback t q :=
  pullback.map t p t q (𝟙 _) i (𝟙 _) (by simp) (by simp [hi])

private theorem isPullback_pullbackSummand {A B : Scheme.{u}} (t : T ⟶ S)
    {p : A ⟶ S} {q : B ⟶ S} (i : A ⟶ B) (hi : i ≫ q = p) :
    IsPullback (pullbackSummand t i hi) (pullback.snd t p) (pullback.snd t q) i := by
  refine IsPullback.of_right ?_ (by simp [pullbackSummand]) (IsPullback.of_hasPullback t q)
  simpa [pullbackSummand, hi] using IsPullback.of_hasPullback t p

variable (t : T ⟶ S) (f : X ⟶ S) (g : Y ⟶ S)

private abbrev pullbackInl : pullback t f ⟶ pullback t (coprod.desc f g) :=
  pullbackSummand t coprod.inl (coprod.inl_desc f g)

private abbrev pullbackInr : pullback t g ⟶ pullback t (coprod.desc f g) :=
  pullbackSummand t coprod.inr (coprod.inr_desc f g)

private def pullbackCoprodIsColimit :
    IsColimit (BinaryCofan.mk (pullbackInl t f g) (pullbackInr t f g)) := by
  have h₁ := isPullback_pullbackSummand t coprod.inl (coprod.inl_desc f g)
  have h₂ := isPullback_pullbackSummand t coprod.inr (coprod.inr_desc f g)
  have : IsOpenImmersion (pullbackInl t f g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₁.flip inferInstance
  have : IsOpenImmersion (pullbackInr t f g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₂.flip inferInstance
  refine (nonempty_isColimit_binaryCofanMk_of_isCompl _ _ ?_).some
  rw [← Scheme.preimage_opensRange_of_isPullback h₁.flip,
    ← Scheme.preimage_opensRange_of_isPullback h₂.flip]
  convert (isCompl_range_inl_inr X Y).map
    (CompleteLatticeHom.setPreimage (pullback.snd t (coprod.desc f g)))
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj]
  rfl

private def pullbackCoprodIso : pullback t f ⨿ pullback t g ≅ pullback t (coprod.desc f g) :=
  (coprodIsCoprod _ _).coconePointUniqueUpToIso (pullbackCoprodIsColimit t f g)

private theorem inl_pullbackCoprodIso_hom :
    coprod.inl ≫ (pullbackCoprodIso t f g).hom = pullbackInl t f g :=
  (coprodIsCoprod (pullback t f) (pullback t g)).comp_coconePointUniqueUpToIso_hom
    (pullbackCoprodIsColimit t f g) ⟨WalkingPair.left⟩

private theorem inr_pullbackCoprodIso_hom :
    coprod.inr ≫ (pullbackCoprodIso t f g).hom = pullbackInr t f g :=
  (coprodIsCoprod (pullback t f) (pullback t g)).comp_coconePointUniqueUpToIso_hom
    (pullbackCoprodIsColimit t f g) ⟨WalkingPair.right⟩

private theorem pullbackCoprodIso_hom_fst :
    (pullbackCoprodIso t f g).hom ≫ pullback.fst t (coprod.desc f g) =
      coprod.desc (pullback.fst t f) (pullback.fst t g) := by
  apply coprod.hom_ext
  · rw [← Category.assoc, inl_pullbackCoprodIso_hom]
    simp [pullbackSummand]
  · rw [← Category.assoc, inr_pullbackCoprodIso_hom]
    simp [pullbackSummand]

/-- Over any test scheme, a degree-`d` Hilbert family of the disjoint union corresponds to
two closed families with finite flat projections whose ranks add pointwise to `d`. -/
def hilbertFunctorCoprodEquiv (f : X ⟶ S) (g : Y ⟶ S) (d : ℕ) (U : (Over S)ᵒᵖ) :
    (hilbertFunctor (coprod.desc f g) d).obj U ≃
      {IJ : (pullback U.unop.hom f).IdealSheafData × (pullback U.unop.hom g).IdealSheafData //
        IsFinite (IJ.1.subschemeι ≫ pullback.fst U.unop.hom f) ∧
        Flat (IJ.1.subschemeι ≫ pullback.fst U.unop.hom f) ∧
        IsFinite (IJ.2.subschemeι ≫ pullback.fst U.unop.hom g) ∧
        Flat (IJ.2.subschemeι ≫ pullback.fst U.unop.hom g) ∧
        ∀ s, (IJ.1.subschemeι ≫ pullback.fst U.unop.hom f).finrank s +
          (IJ.2.subschemeι ≫ pullback.fst U.unop.hom g).finrank s = d} := by
  let e := pullbackCoprodIso U.unop.hom f g
  let p := pullback.fst U.unop.hom f
  let q := pullback.fst U.unop.hom g
  let r := pullback.fst U.unop.hom (coprod.desc f g)
  have he : e.hom ≫ r = coprod.desc p q := pullbackCoprodIso_hom_fst U.unop.hom f g
  have hinv : e.inv ≫ coprod.desc p q = r := by rw [← he, Iso.inv_hom_id_assoc]
  have H : IsPullback e.hom (coprod.desc p q) r (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have H' : IsPullback e.inv r (coprod.desc p q) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [hinv, Category.comp_id]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I
    let K := I.val.comap e.hom
    have h := (mem_hilbertSubfunctor_obj_iff _ _).mp I.property
    exact ⟨⟨K.comap coprod.inl, K.comap coprod.inr⟩,
      (isFiniteLocallyFreeOfDegree_iff_comap_coprod K p q d).mp (h.comap_of_isPullback H)⟩
  · intro IJ
    let K := IJ.val.1.coprod IJ.val.2
    have h := (isFiniteLocallyFreeOfDegree_coprod_iff IJ.val.1 IJ.val.2 p q d).mpr IJ.property
    exact ⟨K.comap e.inv, (mem_hilbertSubfunctor_obj_iff _ _).mpr (h.comap_of_isPullback H')⟩
  · intro I
    apply Subtype.ext
    simp only [coprod_comap]
    rw [← comap_comp, Iso.inv_hom_id, comap_id]
  · intro IJ
    apply Subtype.ext
    simp only [← comap_comp, Iso.hom_inv_id, comap_id, coprod_comap_inl, coprod_comap_inr]

/-- The first ideal in the Hilbert-family decomposition is restriction to the left summand. -/
theorem hilbertFunctorCoprodEquiv_fst_val (f : X ⟶ S) (g : Y ⟶ S)
    (d : ℕ) (U : (Over S)ᵒᵖ) (I : (hilbertFunctor (coprod.desc f g) d).obj U) :
    (hilbertFunctorCoprodEquiv f g d U I).val.1 =
      I.val.comap (pullback.map U.unop.hom f U.unop.hom (coprod.desc f g)
        (𝟙 _) coprod.inl (𝟙 _) (by simp) (by simp)) := by
  dsimp only [hilbertFunctorCoprodEquiv, Equiv.coe_fn_mk]
  rw [← comap_comp, inl_pullbackCoprodIso_hom]
  rfl

/-- The second ideal in the Hilbert-family decomposition is restriction to the right summand. -/
theorem hilbertFunctorCoprodEquiv_snd_val (f : X ⟶ S) (g : Y ⟶ S)
    (d : ℕ) (U : (Over S)ᵒᵖ) (I : (hilbertFunctor (coprod.desc f g) d).obj U) :
    (hilbertFunctorCoprodEquiv f g d U I).val.2 =
      I.val.comap (pullback.map U.unop.hom g U.unop.hom (coprod.desc f g)
        (𝟙 _) coprod.inr (𝟙 _) (by simp) (by simp)) := by
  dsimp only [hilbertFunctorCoprodEquiv, Equiv.coe_fn_mk]
  rw [← comap_comp, inr_pullbackCoprodIso_hom]
  rfl

private theorem pullbackSummand_comp_baseChange {A B : Scheme.{u}} {p : A ⟶ S} {q : B ⟶ S}
    (i : A ⟶ B) (hi : i ≫ q = p) {U V : Over S} (φ : U ⟶ V) :
    pullbackSummand U.hom i hi ≫ ((Over.pullback q).map φ).left =
      ((Over.pullback p).map φ).left ≫ pullbackSummand V.hom i hi := by
  apply pullback.hom_ext <;> simp [pullbackSummand, Over.pullback, Category.assoc]

/-- Restricting a Hilbert family in the test scheme commutes with taking its left summand. -/
theorem hilbertFunctorCoprodEquiv_fst_val_map (f : X ⟶ S) (g : Y ⟶ S)
    (d : ℕ) {U V : (Over S)ᵒᵖ} (φ : U ⟶ V) (I : (hilbertFunctor (coprod.desc f g) d).obj U) :
    (hilbertFunctorCoprodEquiv f g d V ((hilbertFunctor (coprod.desc f g) d).map φ I)).val.1 =
      ((hilbertFunctorCoprodEquiv f g d U I).val.1).comap ((Over.pullback f).map φ.unop).left := by
  rw [hilbertFunctorCoprodEquiv_fst_val, hilbertFunctorCoprodEquiv_fst_val, hilbertFunctor_map_val,
    ← comap_comp, ← comap_comp]
  exact congrArg I.val.comap
    (pullbackSummand_comp_baseChange coprod.inl (coprod.inl_desc f g) φ.unop)

/-- Restricting a Hilbert family in the test scheme commutes with taking its right summand. -/
theorem hilbertFunctorCoprodEquiv_snd_val_map (f : X ⟶ S) (g : Y ⟶ S)
    (d : ℕ) {U V : (Over S)ᵒᵖ} (φ : U ⟶ V) (I : (hilbertFunctor (coprod.desc f g) d).obj U) :
    (hilbertFunctorCoprodEquiv f g d V ((hilbertFunctor (coprod.desc f g) d).map φ I)).val.2 =
      ((hilbertFunctorCoprodEquiv f g d U I).val.2).comap ((Over.pullback g).map φ.unop).left := by
  rw [hilbertFunctorCoprodEquiv_snd_val, hilbertFunctorCoprodEquiv_snd_val, hilbertFunctor_map_val,
    ← comap_comp, ← comap_comp]
  exact congrArg I.val.comap
    (pullbackSummand_comp_baseChange coprod.inr (coprod.inr_desc f g) φ.unop)

end TauCeti.AlgebraicGeometry.Hilbert
