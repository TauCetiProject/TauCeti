/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Neron.BaseChange
public import TauCeti.AlgebraicGeometry.Neron.Localization
public import TauCeti.AlgebraicGeometry.Neron.GroupLaw
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.RingTheory.Kaehler.Section
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Big.BaseChangeHom
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The invariant-differential lattice of a Néron model

For a Néron model `M` of an abelian variety over a base `S`, the sheaf of invariant differentials
is `ω_M = e^* Ω¹_{M/S}`, where `e : S → M` is the identity section; it is the module of invariant
differentials of the group scheme `M`. This file defines the determinant of `ω_M`, the integral
Hodge line, and computes it over a connected base and on an affine chart. It compares invariant
differentials with the generic fibre, with base changes and localizations, and with the conormal
module of an affine chart through the identity section. It also proves functoriality of pullback
along extended homomorphisms of Néron models.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj TensorProduct
open KaehlerDifferential

namespace TauCeti.AlgebraicGeometry.Neron

/-- The unit of a base-changed group scheme projects to the unit of the original group scheme. -/
private theorem baseChange_unit_left_fst {S S' : Scheme.{u}} (g : S' ⟶ S) (G : Over S)
    [GrpObj G] :
    (η[(Over.pullback g).obj G]).left ≫ pullback.fst G.hom g = g ≫ η[G].left := by
  have h := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst g (Grp.mk G) (𝟙_ (Over S'))
  rw [← MonObj.one_eq_one] at h
  simp only [Over.tensorUnit_hom] at h
  exact h

/-- The comparison of iterated base changes of a monoid object along a cartesian square is a
homomorphism for the stepwise monoid structures. -/
private lemma isMonHom_pullbackPullbackIsoOfComm_stepwise
    {T S T' S' : Scheme.{u}} {j : T ⟶ S} {j' : T' ⟶ S'} {g : S' ⟶ S} {g' : T' ⟶ T}
    (sq : IsPullback j' g' g j) (X : Over S) [GrpObj X] :
    letI : MonObj ((Over.pullback g).obj X) := Functor.monObjObj (F := Over.pullback g) X
    letI : MonObj ((Over.pullback j).obj X) := Functor.monObjObj (F := Over.pullback j) X
    @IsMonHom (Over T') _ _ ((Over.pullback j').obj ((Over.pullback g).obj X))
      ((Over.pullback g').obj ((Over.pullback j).obj X))
      (Functor.monObjObj (F := Over.pullback j') ((Over.pullback g).obj X))
      (Functor.monObjObj (F := Over.pullback g') ((Over.pullback j).obj X))
      ((Over.pullbackPullbackIsoOfComm sq.w).hom.app X) :=
  let hsrc : MonObj ((Over.pullback j').obj ((Over.pullback g).obj X)) :=
    Functor.monObjObj (F := Over.pullback j') ((Over.pullback g).obj X)
  let hmid : MonObj ((Over.pullback g').obj ((Over.pullback j).obj X)) :=
    Functor.monObjObj (F := Over.pullback g') ((Over.pullback j).obj X)
  NatTrans.isMonHom_app
    (F := Over.pullback g ⋙ Over.pullback j')
    (G := Over.pullback j ⋙ Over.pullback g') (X := X)
    (hF := hsrc) (hG := hmid) (one := η[X]) (mul := μ[X])
    (Over.pullbackPullbackIsoOfComm sq.w).hom (by simp) (by simp) (by simp) (by simp)

/-- The unit section of a base change of a Néron model is the base change of its unit section. -/
private theorem eta_baseChange_model {T S T' S' : Scheme.{u}} {j : T ⟶ S}
    {j' : T' ⟶ S'} {g : S' ⟶ S} {g' : T' ⟶ T} {A : Over T} [GrpObj A]
    (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    η[(NeronModel.baseChange sq M).model] = η[(Over.pullback g).obj M.model] := by
  let h : MonObj (NeronModel.baseChange sq M).model :=
    Functor.monObjObj (F := Over.pullback g) M.model
  let hsrc : MonObj ((Over.pullback j').obj (NeronModel.baseChange sq M).model) :=
    Functor.monObjObj (F := Over.pullback j') (NeronModel.baseChange sq M).model
  let hmid : MonObj ((Over.pullback g').obj ((Over.pullback j).obj M.model)) :=
    Functor.monObjObj (F := Over.pullback g') ((Over.pullback j).obj M.model)
  let htgt : MonObj ((Over.pullback g').obj A) :=
    Functor.monObjObj (F := Over.pullback g') A
  have h1 : @IsMonHom (Over T') _ _ ((Over.pullback j').obj (NeronModel.baseChange sq M).model)
      ((Over.pullback g').obj ((Over.pullback j).obj M.model)) hsrc hmid
      ((Over.pullbackPullbackIsoOfComm sq.w).hom.app M.model) := by
    exact isMonHom_pullbackPullbackIsoOfComm_stepwise sq M.model
  have h2 : @IsMonHom (Over T') _ _ ((Over.pullback g').obj ((Over.pullback j).obj M.model))
      ((Over.pullback g').obj A) hmid htgt ((Over.pullback g').map M.genericIso.hom) :=
    inferInstance
  have hh : @IsMonHom (Over T') _ _ ((Over.pullback j').obj (NeronModel.baseChange sq M).model)
      ((Over.pullback g').obj A) hsrc htgt (NeronModel.baseChange sq M).genericIso.hom := by
    rw [NeronModel.baseChange_genericIso_hom]
    exact @instIsMonHomComp (Over T') _ _ _ _ _
      hsrc hmid htgt
      ((Over.pullbackPullbackIsoOfComm sq.w).hom.app M.model)
      ((Over.pullback g').map M.genericIso.hom) h1 h2
  have heq : h = (NeronModel.baseChange sq M).grpObj.toMonObj :=
    (NeronModel.baseChange sq M).eq_toMonObj_of_isMonHom h hh
  exact (congrArg (fun o : MonObj (NeronModel.baseChange sq M).model => o.one) heq).symm

variable {T S : Scheme.{u}} {j : T ⟶ S} {A : Over T} [GrpObj A]

/-- The unit section of a Néron model restricts to the unit section of the generic fibre. -/
theorem eta_left_comp_genericι (M : NeronModel j A) :
    η[A].left ≫ M.genericι = j ≫ η[M.model].left := by
  rw [← Model.genericIso_inv_left_fst, ← Category.assoc]
  have h : η[A].left ≫ M.genericIso.inv.left =
      η[(Over.pullback j).obj M.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom M.genericIso.inv)
  rw [h]
  exact baseChange_unit_left_fst j M.model

namespace NeronDifferentials

/-- The determinant of the invariant differentials of a Néron model: the integral Hodge line. -/
noncomputable abbrev det (M : NeronModel j A) : InvertibleSheaf S :=
  FiniteLocallyFreeSheaf.det (TauCeti.GroupScheme.invariantDifferentialsBundle M.model)

/-- The identity section of a Néron model pulls back its invariant differentials to those of
the generic fibre. -/
noncomputable def genericIso (M : NeronModel j A) :
    (Scheme.Modules.pullback j).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials A :=
  TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso j M.model A
    M.genericι M.isPullback_genericι (eta_left_comp_genericι M)

/-- Base change of the invariant differentials of a Néron model along a smooth morphism of
bases. -/
noncomputable def baseChangeIso {T' S' : Scheme.{u}} {j' : T' ⟶ S'} {g' : T' ⟶ T}
    {g : S' ⟶ S} (sq : IsPullback j' g' g j) [Smooth g] (M : NeronModel j A) :
    (Scheme.Modules.pullback g).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials
        (NeronModel.baseChange sq M).model := by
  let N := NeronModel.baseChange sq M
  let p := pullback.fst M.model.hom g
  let H : IsPullback p N.model.hom M.model.hom g :=
    IsPullback.of_hasPullback M.model.hom g
  have hunit : η[N.model].left ≫ p = g ≫ η[M.model].left := by
    rw [show η[N.model] = η[(Over.pullback g).obj M.model] from eta_baseChange_model sq M]
    exact baseChange_unit_left_fst g M.model
  exact TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso g M.model N.model p H hunit

/-- Localization of the invariant differentials of a Néron model at a point of the base. -/
noncomputable def localize {S : Scheme.{u}} [IsIntegral S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (Scheme.Modules.pullback (S.fromSpecStalk s)).obj
        (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
      TauCeti.GroupScheme.invariantDifferentials
        ((Over.pullback (S.fromSpecStalk s)).obj M.model) :=
  let g := S.fromSpecStalk s
  let p := pullback.fst M.model.hom g
  let H : IsPullback p ((Over.pullback g).obj M.model).hom M.model.hom g :=
    IsPullback.of_hasPullback M.model.hom g
  TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso g M.model
    ((Over.pullback g).obj M.model) p H (baseChange_unit_left_fst g M.model)

/-- The determinant (integral Hodge line) commutes with localization of a Néron model. -/
noncomputable def detLocalize {S : Scheme.{u}} [IsIntegral S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (InvertibleSheaf.pullback (S.fromSpecStalk s)).obj (det M) ≅
      FiniteLocallyFreeSheaf.det
        (@TauCeti.GroupScheme.invariantDifferentialsBundle _
          ((Over.pullback (S.fromSpecStalk s)).obj M.model) inferInstance
          (MorphismProperty.of_isPullback (P := @Smooth)
            (IsPullback.of_hasPullback M.model.hom (S.fromSpecStalk s)) M.smooth)) := by
  let g := S.fromSpecStalk s
  have hSmooth : Smooth ((Over.pullback g).obj M.model).hom :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback M.model.hom g) M.smooth
  let bM := TauCeti.GroupScheme.invariantDifferentialsBundle M.model
  let bN := @TauCeti.GroupScheme.invariantDifferentialsBundle _
    ((Over.pullback g).obj M.model) inferInstance hSmooth
  let eModule : ((FiniteLocallyFreeSheaf.pullback g).obj bM).obj ≅ bN.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g bM) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback g).obj
        (TauCeti.GroupScheme.invariantDifferentialsBundle_obj M.model)) ≪≫
      localize M s ≪≫
      eqToIso (TauCeti.GroupScheme.invariantDifferentialsBundle_obj
        ((Over.pullback g).obj M.model)).symm
  let e : (FiniteLocallyFreeSheaf.pullback g).obj bM ≅ bN :=
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree (Spec (S.presheaf.stalk s)))
      eModule
  exact FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g e

/-- `baseChangeHom` is compatible with replacing the test morphism by an equal one. -/
private lemma baseChangeHom_congr {S S' Y : Scheme.{u}} {f : S' ⟶ S}
    {M : S.Modules} {N : S'.Modules}
    (θ : (Scheme.Modules.pullback f).obj M ⟶ N) {q q' : Y ⟶ S'} (h : q = q') :
    Scheme.Modules.baseChangeHom θ q =
      (Scheme.Modules.pullbackCongr (congrArg (· ≫ f) h)).hom.app M ≫
        Scheme.Modules.baseChangeHom θ q' ≫
          (Scheme.Modules.pullbackCongr h).inv.app N := by
  cases h
  simp [Scheme.Modules.pullbackCongr]

omit [GrpObj A] in
/-- The commutative square expressing that a morphism of model schemes is over the base. -/
private theorem pullbackMapCommSq {B : Over T} {M : NeronModel j A} {N : NeronModel j B}
    (f : M.model ⟶ N.model) : CommSq f.left M.model.hom N.model.hom (𝟙 S) :=
  CommSq.mk (by rw [Over.w f, Category.comp_id])

/-- The map on invariant differentials induced by a morphism of models extending the identity on
the base, compatible with the identity sections. -/
noncomputable def pullbackMap {B : Over T} [GrpObj B] (M : NeronModel j A)
    (N : NeronModel j B) (f : M.model ⟶ N.model)
    (hleft : η[M.model].left ≫ f.left = η[N.model].left) :
    TauCeti.GroupScheme.invariantDifferentials N.model ⟶
      TauCeti.GroupScheme.invariantDifferentials M.model :=
  (Scheme.Modules.pullbackCongr hleft).inv.app
      N.model.hom.relativeDifferentials ≫
    Scheme.Modules.baseChangeHom (pullbackMapCommSq f).relativeDifferentialsPullbackHom
      η[M.model].left

/-- The map induced on invariant differentials by an extended homomorphism of Néron models. -/
noncomputable def pullback {B : Over T} [GrpObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ] :
    TauCeti.GroupScheme.invariantDifferentials N.model ⟶
      TauCeti.GroupScheme.invariantDifferentials M.model :=
  let f : M.model ⟶ N.model := NeronModel.extendHom M N φ
  have hleft : η[M.model].left ≫ f.left = η[N.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom f)
  pullbackMap M N f hleft

private lemma pullbackMap_congr {B : Over T} [GrpObj B] {M : NeronModel j A}
    {N : NeronModel j B} {f g : M.model ⟶ N.model} (hfg : f = g)
    (hf : η[M.model].left ≫ f.left = η[N.model].left)
    (hg : η[M.model].left ≫ g.left = η[N.model].left) :
    pullbackMap M N f hf = pullbackMap M N g hg := by
  subst hfg
  rfl

private lemma pullback_eq_pullbackMap {B : Over T} [GrpObj B] {M : NeronModel j A}
    {N : NeronModel j B} (φ : A ⟶ B) [IsMonHom φ]
    (hleft : η[M.model].left ≫ (NeronModel.extendHom M N φ).left =
      η[N.model].left) :
    pullback (M := M) (N := N) φ =
      pullbackMap M N (NeronModel.extendHom M N φ) hleft := by
  unfold pullback
  dsimp only

private lemma pullbackMap_id (M : NeronModel j A)
    (hleft : η[M.model].left ≫ Over.Hom.left (𝟙 M.model) = η[M.model].left) :
    pullbackMap M M (𝟙 M.model) hleft =
      𝟙 (TauCeti.GroupScheme.invariantDifferentials M.model) := by
  simp only [Over.id_left] at hleft ⊢
  unfold pullbackMap
  have hθ : (pullbackMapCommSq (𝟙 M.model)).relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackId M.model.left).hom.app
        M.model.hom.relativeDifferentials := by
    simp [CommSq.relativeDifferentialsPullbackHom_id]
  rw [hθ, Scheme.Modules.baseChangeHom_pullbackId_hom_app]
  change (Scheme.Modules.pullbackCongr hleft).inv.app
      M.model.hom.relativeDifferentials ≫
    (Scheme.Modules.pullbackCongr (Category.comp_id (η[M.model].left))).hom.app
      M.model.hom.relativeDifferentials =
    𝟙 ((Scheme.Modules.pullback (η[M.model].left)).obj M.model.hom.relativeDifferentials)
  simp only [Scheme.Modules.pullbackCongr, eqToIso, eqToHom_app, eqToHom_trans,
    eqToHom_refl]

/-- Transporting the base change of the three-step section through a composite section. -/
private lemma baseChangeHom_comp_eq {S M N P : Scheme.{u}}
    {eM : S ⟶ M} {eN : S ⟶ N} {h : M ⟶ N} {k : N ⟶ P}
    {ΩN : N.Modules} {ΩP : P.Modules}
    (β : (Scheme.Modules.pullback k).obj ΩP ⟶ ΩN)
    {eP : S ⟶ P} (hf : eM ≫ h = eN) (hg : eN ≫ k = eP) :
    (Scheme.Modules.pullbackCongr
        (by rw [← Category.assoc, hf, hg] : eM ≫ (h ≫ k) = eP)).inv.app ΩP ≫
        (Scheme.Modules.pullbackCongr (Category.assoc eM h k).symm).hom.app ΩP ≫
        Scheme.Modules.baseChangeHom β (eM ≫ h) =
      (Scheme.Modules.pullbackCongr hg).inv.app ΩP ≫
        Scheme.Modules.baseChangeHom β eN ≫
        (Scheme.Modules.pullbackCongr hf).inv.app ΩN := by
  have hfg : eM ≫ (h ≫ k) = eP := by rw [← Category.assoc, hf, hg]
  have hprefix :
      (Scheme.Modules.pullbackCongr hfg).inv.app ΩP ≫
          (Scheme.Modules.pullbackCongr (Category.assoc eM h k).symm).hom.app ΩP ≫
          (Scheme.Modules.pullbackCongr (congrArg (· ≫ k) hf)).hom.app ΩP =
        (Scheme.Modules.pullbackCongr hg).inv.app ΩP := by
    simp only [Scheme.Modules.pullbackCongr, eqToIso, eqToHom_app, eqToHom_trans]
  rw [baseChangeHom_congr β hf]
  calc
    (Scheme.Modules.pullbackCongr hfg).inv.app ΩP ≫
        (Scheme.Modules.pullbackCongr (Category.assoc eM h k).symm).hom.app ΩP ≫
        ((Scheme.Modules.pullbackCongr (congrArg (· ≫ k) hf)).hom.app ΩP ≫
          Scheme.Modules.baseChangeHom β eN ≫
          (Scheme.Modules.pullbackCongr hf).inv.app ΩN)
      = ((Scheme.Modules.pullbackCongr hfg).inv.app ΩP ≫
          (Scheme.Modules.pullbackCongr (Category.assoc eM h k).symm).hom.app ΩP ≫
          (Scheme.Modules.pullbackCongr (congrArg (· ≫ k) hf)).hom.app ΩP) ≫
          (Scheme.Modules.baseChangeHom β eN ≫
            (Scheme.Modules.pullbackCongr hf).inv.app ΩN) := by
          simp only [Category.assoc]
    _ = ((Scheme.Modules.pullbackCongr hg).inv.app ΩP) ≫
          (Scheme.Modules.baseChangeHom β eN ≫
            (Scheme.Modules.pullbackCongr hf).inv.app ΩN) := by
          rw [hprefix]
    _ = (Scheme.Modules.pullbackCongr hg).inv.app ΩP ≫
          Scheme.Modules.baseChangeHom β eN ≫
          (Scheme.Modules.pullbackCongr hf).inv.app ΩN := rfl

/-- Compatibility of the base-change factor with a composite of section equalities. -/
private lemma baseChangeHom_pullbackMap_comp_eq {S M N P : Scheme.{u}}
    {eM : S ⟶ M} {eN : S ⟶ N} {h : M ⟶ N} {k : N ⟶ P}
    {ΩM : M.Modules} {ΩN : N.Modules} {ΩP : P.Modules}
    (α : (Scheme.Modules.pullback h).obj ΩN ⟶ ΩM)
    (β : (Scheme.Modules.pullback k).obj ΩP ⟶ ΩN)
    (grel : (Scheme.Modules.pullback (h ≫ k)).obj ΩP ⟶ ΩM)
    {eP : S ⟶ P} (hf : eM ≫ h = eN) (hg : eN ≫ k = eP)
    (hgrel : grel = (Scheme.Modules.pullbackComp h k).inv.app ΩP ≫
      (Scheme.Modules.pullback h).map β ≫ α) :
    (Scheme.Modules.pullbackCongr
        (by rw [← Category.assoc, hf, hg] : eM ≫ (h ≫ k) = eP)).inv.app ΩP ≫
        Scheme.Modules.baseChangeHom grel eM =
      ((Scheme.Modules.pullbackCongr hg).inv.app ΩP ≫
          Scheme.Modules.baseChangeHom β eN) ≫
        ((Scheme.Modules.pullbackCongr hf).inv.app ΩN ≫
          Scheme.Modules.baseChangeHom α eM) := by
  have hfg : eM ≫ (h ≫ k) = eP := by rw [← Category.assoc, hf, hg]
  have hcomp : Scheme.Modules.baseChangeHom grel eM =
      (Scheme.Modules.pullbackCongr (Category.assoc eM h k).symm).hom.app ΩP ≫
        Scheme.Modules.baseChangeHom β (eM ≫ h) ≫
        Scheme.Modules.baseChangeHom α eM := by
    rw [hgrel]
    exact Scheme.Modules.baseChangeHom_pullbackComp_inv_app_comp
      (f := k) (f' := h) (M := ΩP) (N := ΩN) (N' := ΩM)
      β α (q := eM)
  have hpre := baseChangeHom_comp_eq (eM := eM) (eN := eN) (h := h) (k := k)
    (ΩN := ΩN) (ΩP := ΩP) β hf hg
  rw [hcomp]
  calc
    (Scheme.Modules.pullbackCongr hfg).inv.app ΩP ≫
        ((Scheme.Modules.pullbackCongr (Category.assoc eM h k).symm).hom.app ΩP ≫
          Scheme.Modules.baseChangeHom β (eM ≫ h) ≫
          Scheme.Modules.baseChangeHom α eM)
      = ((Scheme.Modules.pullbackCongr hfg).inv.app ΩP ≫
          (Scheme.Modules.pullbackCongr (Category.assoc eM h k).symm).hom.app ΩP ≫
          Scheme.Modules.baseChangeHom β (eM ≫ h)) ≫
          Scheme.Modules.baseChangeHom α eM := by
          simp only [Category.assoc]
    _ = ((Scheme.Modules.pullbackCongr hg).inv.app ΩP ≫
          Scheme.Modules.baseChangeHom β eN ≫
          (Scheme.Modules.pullbackCongr hf).inv.app ΩN) ≫
          Scheme.Modules.baseChangeHom α eM := by
          rw [hpre]
    _ = ((Scheme.Modules.pullbackCongr hg).inv.app ΩP ≫
          Scheme.Modules.baseChangeHom β eN) ≫
          ((Scheme.Modules.pullbackCongr hf).inv.app ΩN ≫
            Scheme.Modules.baseChangeHom α eM) := by
          simp only [Category.assoc]

private theorem pullbackMap_comp {B C : Over T} [GrpObj B] [GrpObj C]
    {M : NeronModel j A} {N : NeronModel j B} {P : NeronModel j C}
    (f : M.model ⟶ N.model) (g : N.model ⟶ P.model)
    (hf : η[M.model].left ≫ f.left = η[N.model].left)
    (hg : η[N.model].left ≫ g.left = η[P.model].left) :
    pullbackMap M P (f ≫ g)
        (by rw [Over.comp_left, ← Category.assoc, hf, hg] :
          η[M.model].left ≫ (f ≫ g).left = η[P.model].left) =
      pullbackMap N P g hg ≫ pullbackMap M N f hf := by
  have hfg : η[M.model].left ≫ (f ≫ g).left = η[P.model].left := by
    rw [Over.comp_left, ← Category.assoc, hf, hg]
  let eM := η[M.model].left
  let eN := η[N.model].left
  let ΩN := N.model.hom.relativeDifferentials
  let ΩP := P.model.hom.relativeDifferentials
  let α := (pullbackMapCommSq f).relativeDifferentialsPullbackHom
  let β := (pullbackMapCommSq g).relativeDifferentialsPullbackHom
  let grel := (pullbackMapCommSq (f ≫ g)).relativeDifferentialsPullbackHom
  have hgrel : grel = (Scheme.Modules.pullbackComp f.left g.left).inv.app ΩP ≫
        (Scheme.Modules.pullback f.left).map β ≫ α := by
    have h := CategoryTheory.CommSq.relativeDifferentialsPullbackHom_comp
      (pullbackMapCommSq f) (pullbackMapCommSq g)
    simpa [α, β, grel] using h
  unfold pullbackMap
  change (Scheme.Modules.pullbackCongr hfg).inv.app ΩP ≫
      Scheme.Modules.baseChangeHom grel eM =
    ((Scheme.Modules.pullbackCongr hg).inv.app ΩP ≫
        Scheme.Modules.baseChangeHom β eN) ≫
      ((Scheme.Modules.pullbackCongr hf).inv.app ΩN ≫
        Scheme.Modules.baseChangeHom α eM)
  exact baseChangeHom_pullbackMap_comp_eq (h := f.left) (k := g.left)
    α β grel hf hg hgrel

/-- Pullback of invariant differentials along the identity of a model is the identity. -/
theorem map_id (M : NeronModel j A) :
    pullback (M := M) (N := M) (A := A) (B := A) (𝟙 A) =
      𝟙 (TauCeti.GroupScheme.invariantDifferentials M.model) := by
  let f : M.model ⟶ M.model := M.extendHom M (𝟙 A)
  have hf : η[M.model].left ≫ f.left = η[M.model].left := by
    rw [show f = 𝟙 M.model from NeronModel.extendHom_id M]
    simp only [Over.id_left, Category.comp_id]
  have hg : η[M.model].left ≫ Over.Hom.left (𝟙 M.model) = η[M.model].left := by
    rw [Over.id_left, Category.comp_id]
  rw [pullback_eq_pullbackMap (M := M) (N := M) (𝟙 A) hf]
  rw [pullbackMap_congr (A := A) (M := M) (N := M) (f := f)
    (g := 𝟙 M.model) (NeronModel.extendHom_id M) hf hg]
  exact pullbackMap_id M hg

/-- Pullback of invariant differentials is contravariantly functorial in the morphism of models. -/
theorem map_comp {B C : Over T} [GrpObj B] [GrpObj C]
    {M : NeronModel j A} {N : NeronModel j B} {P : NeronModel j C}
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ] :
    pullback (M := M) (N := P) (φ ≫ ψ) =
      pullback (M := N) (N := P) ψ ≫ pullback (M := M) (N := N) φ := by
  have : IsMonHom (φ ≫ ψ) := inferInstance
  let fφ := NeronModel.extendHom M N φ
  let fψ := NeronModel.extendHom N P ψ
  let fcomp := NeronModel.extendHom M P (φ ≫ ψ)
  have hfcomp : fcomp = fφ ≫ fψ := (NeronModel.extendHom_comp M N P φ ψ).symm
  have hφ : η[M.model].left ≫ fφ.left = η[N.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom fφ)
  have hψ : η[N.model].left ≫ fψ.left = η[P.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom fψ)
  have hcomp : η[M.model].left ≫ fcomp.left = η[P.model].left :=
    congrArg Over.Hom.left (IsMonHom.one_hom fcomp)
  have hcomp' : η[M.model].left ≫ (fφ ≫ fψ).left = η[P.model].left := by
    rw [← hfcomp]
    exact hcomp
  rw [pullback_eq_pullbackMap (M := M) (N := P) (φ ≫ ψ) hcomp]
  rw [pullbackMap_congr (A := A) (M := M) (N := P) (f := fcomp)
    (g := fφ ≫ fψ) hfcomp hcomp hcomp']
  rw [show pullback (M := N) (N := P) ψ ≫ pullback (M := M) (N := N) φ =
      pullbackMap N P fψ hψ ≫ pullbackMap M N fφ hφ from by
    rw [pullback_eq_pullbackMap (M := N) (N := P) ψ hψ,
      pullback_eq_pullbackMap (M := M) (N := N) φ hφ]]
  exact pullbackMap_comp fφ fψ hφ hψ

/-- The invariant differentials of a Néron model of an abelian variety have rank its dimension at
every point of a connected base. -/
theorem rank {K : Type u} [Field K] {S : Scheme.{u}} {j : Spec (.of K) ⟶ S}
    [PreconnectedSpace S] (A : AbelianVariety K) (M : NeronModel j A.toOver)
    {g : ℕ} (hg : A.dim = g) (s : S) :
    (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank s = g := by
  have hdim : Module.finrank K A.TangentSpace = g := by
    have h : (Module.finrank K A.TangentSpace : WithBot ℕ∞) = A.dim :=
      A.finrank_tangentSpace_eq_dim
    have h2 : (Module.finrank K A.TangentSpace : WithBot ℕ∞) = (g : WithBot ℕ∞) := by
      rw [h, hg]
    exact_mod_cast h2
  obtain ⟨x⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hpb : ((FiniteLocallyFreeSheaf.pullback j).obj
        (TauCeti.GroupScheme.invariantDifferentialsBundle M.model)).rank x =
      (TauCeti.GroupScheme.invariantDifferentialsBundle A.toOver).rank x := by
    let e : (Scheme.Modules.pullback j).obj
          (TauCeti.GroupScheme.invariantDifferentials M.model) ≅
        TauCeti.GroupScheme.invariantDifferentials A.toOver := genericIso M
    let eB : ((FiniteLocallyFreeSheaf.pullback j).obj
          (TauCeti.GroupScheme.invariantDifferentialsBundle M.model)).obj ≅
        (TauCeti.GroupScheme.invariantDifferentialsBundle A.toOver).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j
          (TauCeti.GroupScheme.invariantDifferentialsBundle M.model)) ≪≫
        eqToIso (congrArg (Scheme.Modules.pullback j).obj
          (TauCeti.GroupScheme.invariantDifferentialsBundle_obj M.model)) ≪≫
        e ≪≫
        eqToIso (TauCeti.GroupScheme.invariantDifferentialsBundle_obj
          A.toOver).symm
    rw [FiniteLocallyFreeSheaf.rank_eq_of_iso eB]
  have hrankA : (TauCeti.GroupScheme.invariantDifferentialsBundle A.toOver).rank x =
      Module.finrank K A.TangentSpace := by
    simpa using TauCeti.GroupScheme.rank_invariantDifferentialsBundle_apply
      (G := A.toOver) (n := Module.finrank K A.TangentSpace) x
  have h0 : (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank (j x) = g := by
    rw [← FiniteLocallyFreeSheaf.rank_pullback_apply j
      (TauCeti.GroupScheme.invariantDifferentialsBundle M.model) x, hpb, hrankA, hdim]
  exact ((TauCeti.GroupScheme.invariantDifferentialsBundle M.model).rank
    |>.apply_eq_of_preconnectedSpace s (j x)).trans h0

/-- The identification of the section of the invariant-differential bundle over an affine chart
with the affine global-sections module of pulled-back relative differentials. -/
private noncomputable def affineColieSectionsIso {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left) [IsOpenImmersion chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[M.model].left) :
    (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).obj ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde (ModuleCat.of B Ω[B⁄R]))) := by
  let ΩM := M.model.hom.relativeDifferentials
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let u : Spec (.of R) ⟶ Spec (.of B) := Spec.map εR
  let stB : Spec (.of B) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R B))
  let idR : Spec (.of R) ⟶ Spec (.of R) := 𝟙 (Spec (.of R))
  let sq : CommSq chart stB M.model.hom idR :=
    CommSq.mk (by rw [hchart, Category.comp_id])
  have hzero : IsZero idR.relativeDifferentials :=
    Scheme.Hom.isZero_relativeDifferentials_of_isOpenImmersion idR
  let chartIso : (Scheme.Modules.pullback chart).obj ΩM ≅ stB.relativeDifferentials :=
    @asIso _ _ _ _ sq.relativeDifferentialsPullbackHom
      (CommSq.isIso_relativeDifferentialsPullbackHom_of_isOpenImmersion sq hzero)
  let specIso : stB.relativeDifferentials ≅ tilde ΩB :=
    AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso (Spec (.of B)) R ≪≫
      AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of B)
  let p1 : TauCeti.GroupScheme.invariantDifferentials M.model ≅
      (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback chart).obj ΩM) :=
    (Scheme.Modules.pullbackCompIsoOfEq hu).symm.app ΩM
  let p2 : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback chart).obj ΩM) ≅
      (Scheme.Modules.pullback u).obj (tilde ΩB) :=
    (Scheme.Modules.pullback u).mapIso (chartIso ≪≫ specIso)
  let bIso : (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).obj ≅
      TauCeti.GroupScheme.invariantDifferentials M.model :=
    eqToIso (TauCeti.GroupScheme.invariantDifferentialsBundle_obj M.model)
  exact (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).mapIso
    (bIso ≪≫ p1 ≪≫ p2)

/-- **The conormal module at the identity is the invariant-differential lattice.** On an affine
base `S = Spec R`, let `chart : Spec B ⟶ M` be an affine open chart of a Néron model `M` through the
identity section, with augmentation `ε : B →ₐ[R] R` given by the identity section. Then the
conormal module `ker ε / (ker ε)²` is the module of global sections of `ω_M`. The chart is an
arbitrary affine open, not necessarily a group scheme. -/
noncomputable def affineColie {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {T : Scheme.{u}} {j : T ⟶ Spec (.of R)} {A : Over T} [GrpObj A]
    (M : NeronModel j A) (chart : Spec (.of B) ⟶ M.model.left) [IsOpenImmersion chart]
    (hchart : chart ≫ M.model.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[M.model].left) :
    (RingHom.ker (ε : B →+* R)).Cotangent ≃ₗ[R]
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (TauCeti.GroupScheme.invariantDifferentialsBundle M.model).obj := by
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let Ψ := affineColieSectionsIso M chart hchart ε hu
  letI : Algebra B R := (ε : B →+* R).toAlgebra
  haveI : IsScalarTower R B R :=
    IsScalarTower.of_algebraMap_eq' (by ext r; exact (ε.commutes r).symm)
  let tildeIso : ΩB ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of B)).obj (tilde ΩB) :=
    (AlgebraicGeometry.tilde.toTildeΓNatIso (R := CommRingCat.of B)).app ΩB
  let Ωiso : ModuleCat.of R (R ⊗[B] Ω[B⁄R]) ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde ΩB)) :=
    (ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := R) ΩB).symm ≪≫
      (ModuleCat.extendScalars (ε : B →+* R)).mapIso tildeIso ≪≫
      CommRingCat.Hom.moduleSpecΓPullbackIso εR (tilde ΩB)
  exact ε.kerCotangentEquivTensorKaehler ≪≫ₗ
    (Ωiso ≪≫ Ψ.symm).toLinearEquiv

end NeronDifferentials

end TauCeti.AlgebraicGeometry.Neron
