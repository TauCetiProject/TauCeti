/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.CoextendScalars
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The right adjoint of derived direct image between affine schemes

Under the affine derived equivalences, `R(Spec φ)_*` on complexes with quasi-coherent cohomology
is restriction of scalars along `φ : R ⟶ S`. Its right adjoint is obtained by transporting total
right derived coextension of scalars through the same equivalences. This works for any ring map.
The counit is the affine trace. On a K-injective representative it is induced by evaluation at
`1` in each degree.

## References

* [Stacks Project, Section 48.3](https://stacks.math.columbia.edu/tag/0A9D)
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe u a b c d

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)
  [HasDerivedCategory.{a} (ModuleCat.{u} R)] [HasDerivedCategory.{b} (ModuleCat.{u} S)]
  [HasDerivedCategory.{c} (Spec R).Modules] [HasDerivedCategory.{d} (Spec S).Modules]

local notation "push" => Scheme.Modules.pushforward (Spec.map φ)
local notation "tildeR" => tilde.functor R
local notation "tildeS" => tilde.functor S
local notation "shape" => ComplexShape.up ℤ

/-- The derived direct image of an associated complex is the associated complex of its
restriction of scalars. -/
def derivedTildeRestrictScalarsIsoTotalDirectImage :
    (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙ (tildeR).mapDerivedCategory ≅
      (tildeS).mapDerivedCategory ⋙ (Spec.map φ).totalDirectImage := by
  let q := Q (C := ModuleCat.{u} S)
  let qR := Q (C := (Spec R).Modules)
  let F := (tildeS).mapHomologicalComplex shape
  haveI (P : CochainComplex (ModuleCat.{u} S) ℤ) :
      IsIso ((Functor.whiskerLeft F (push).rightDerivedFunctorUnit).app P) :=
    (Spec.map φ).isIso_rightDerivedFunctorUnit_pushforward_app (F.obj P) fun n ↦
      inferInstanceAs (((tildeS).obj (P.X n)).IsQuasicoherent)
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft F (push).rightDerivedFunctorUnit)
  let e' := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso (tildeRestrictScalarsNatIso φ) shape ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (tildeS ⋙ push)) shape).symm) qR
  let e'' := Functor.associator F ((push).mapHomologicalComplex shape) qR ≪≫
    asIso (Functor.whiskerLeft F (push).rightDerivedFunctorUnit) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tildeS).mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _
  exact Localization.liftNatIso q (HomologicalComplex.quasiIso (ModuleCat.{u} S) shape)
    ((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex shape ⋙
      (tildeR).mapHomologicalComplex shape ⋙ qR) _ _ _ (e' ≪≫ e'')

instance : NatTrans.CommShift (derivedTildeRestrictScalarsIsoTotalDirectImage φ).hom ℤ := by
  let F := (tildeS).mapDerivedCategory ⋙ (Spec.map φ).totalDirectImage
  have : NatTrans.CommShift (Localization.Lifting.iso Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) shape) (Q ⋙ F) F).hom ℤ := by
    -- The localization lift of a functor already factoring through Q uses the identity.
    change NatTrans.CommShift (𝟙 (Q ⋙ F)) ℤ
    infer_instance
  simp only [derivedTildeRestrictScalarsIsoTotalDirectImage, Localization.liftNatIso_hom,
    Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, asIso_hom]
  apply NatTrans.CommShift.liftNatTrans

/-- At the image of a cochain complex, the derived comparison is induced by the termwise
tilde comparison followed by the map to total direct image. -/
lemma derivedTildeRestrictScalarsIsoTotalDirectImage_hom_app_Q_obj
    (P : CochainComplex (ModuleCat.{u} S) ℤ) :
    (derivedTildeRestrictScalarsIsoTotalDirectImage φ).hom.app (Q.obj P) =
      (tildeR).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.hom.app P) ≫
      (tildeR).mapDerivedCategoryFactors.hom.app
        (((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex shape).obj P) ≫
      Q.map ((Functor.mapHomologicalComplexCompIso (tildeRestrictScalarsNatIso φ) shape ≪≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (tildeS ⋙ push)) shape).symm).hom.app P) ≫
      (push).rightDerivedFunctorUnit.app (((tildeS).mapHomologicalComplex shape).obj P) ≫
      (Spec.map φ).totalDirectImage.map ((tildeS).mapDerivedCategoryFactors.inv.app P) := by
  simp [derivedTildeRestrictScalarsIsoTotalDirectImage, Localization.Lifting.iso,
    Category.assoc]

/-- Under the affine derived equivalences, the total direct image is restriction of scalars. -/
def affineEquivTotalDirectImageIso :
    (DQCoh.affineEquiv S).inverse ⋙ (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙
      (DQCoh.affineEquiv R).functor ≅
      (Spec.map φ).totalDirectImageDQCoh := by
  let eS := DQCoh.affineEquiv S
  let P := DQCoh (Spec R)
  refine Iso.inverseCompIso (G := eS) ?_
  refine (P.fullyFaithfulι.whiskeringRight _).preimageIso ?_
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory
      (DQCoh.affineEquivFunctorIso R) ≪≫
    derivedTildeRestrictScalarsIsoTotalDirectImage φ ≪≫
    Functor.isoWhiskerRight (DQCoh.affineEquivFunctorIso S).symm (Spec.map φ).totalDirectImage ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft eS.functor (Spec.map φ).totalDirectImageDQCohCompιIso.symm ≪≫
    (Functor.associator _ _ _).symm

/-- Under the inclusion of quasi-coherent complexes, the affine equivalence comparison
is the sheaf comparison transported along the equivalences. -/
lemma affineEquivTotalDirectImageIso_hom_app
    (K : (DQCoh (Spec S)).FullSubcategory) :
    (DQCoh (Spec R)).ι.map ((affineEquivTotalDirectImageIso φ).hom.app K) ≫
      (Spec.map φ).totalDirectImageDQCohCompιIso.hom.app K =
      (DQCoh.affineEquivFunctorIso R).hom.app
        ((ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.obj
          ((DQCoh.affineEquiv S).inverse.obj K)) ≫
      (derivedTildeRestrictScalarsIsoTotalDirectImage φ).hom.app
        ((DQCoh.affineEquiv S).inverse.obj K) ≫
      (Spec.map φ).totalDirectImage.map
        ((DQCoh.affineEquivFunctorIso S).inv.app ((DQCoh.affineEquiv S).inverse.obj K)) ≫
      (Spec.map φ).totalDirectImage.map
        ((DQCoh (Spec S)).ι.map ((DQCoh.affineEquiv S).counitIso.hom.app K)) := by
  simp [affineEquivTotalDirectImageIso, Category.assoc]

/-- The inverse affine equivalence commutes with shifts via its adjunction. -/
instance DQCoh.commShiftAffineEquivInverse (A : CommRingCat.{u})
    [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (Spec A).Modules] :
    (DQCoh.affineEquiv A).inverse.CommShift ℤ :=
  (DQCoh.affineEquiv A).commShiftInverse ℤ

local instance (A : CommRingCat.{u}) [HasDerivedCategory (ModuleCat.{u} A)]
    [HasDerivedCategory (Spec A).Modules] : (DQCoh.affineEquiv A).CommShift ℤ :=
  (DQCoh.affineEquiv A).commShift_of_functor ℤ

instance : NatTrans.CommShift (affineEquivTotalDirectImageIso φ).hom ℤ := by
  let eS := DQCoh.affineEquiv S
  let P := DQCoh (Spec R)
  let F := (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory
  let i : (F ⋙ (DQCoh.affineEquiv R).functor) ⋙ P.ι ≅
      (eS.functor ⋙ (Spec.map φ).totalDirectImageDQCoh) ⋙ P.ι :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (DQCoh.affineEquivFunctorIso R) ≪≫
      derivedTildeRestrictScalarsIsoTotalDirectImage φ ≪≫
      Functor.isoWhiskerRight (DQCoh.affineEquivFunctorIso S).symm (Spec.map φ).totalDirectImage ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft eS.functor (Spec.map φ).totalDirectImageDQCohCompιIso.symm ≪≫
      (Functor.associator _ _ _).symm
  have hi : NatTrans.CommShift i.hom ℤ := by
    simp only [i, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  let j := (P.fullyFaithfulι.whiskeringRight _).preimageIso i
  have hj : Functor.whiskerRight j.hom P.ι = i.hom :=
    (P.fullyFaithfulι.whiskeringRight _).map_preimage _
  have : NatTrans.CommShift (Functor.whiskerRight j.hom P.ι) ℤ := hj.symm ▸ hi
  have : NatTrans.CommShift j.hom ℤ := NatTrans.CommShift.of_comp_faithful P.ι
  -- Identify the comparison built from j to apply the shift instances for its factors.
  change NatTrans.CommShift (Iso.inverseCompIso (G := eS) j).hom ℤ
  simp only [Iso.inverseCompIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The right adjoint to affine total direct image, in particular for finite morphisms. -/
def affinePushforwardRightAdjoint :
    (DQCoh (Spec R)).FullSubcategory ⥤ (DQCoh (Spec S)).FullSubcategory :=
  (DQCoh.affineEquiv R).inverse ⋙ (ModuleCat.coextendScalars φ.hom).rightDerivedFunctor ⋙
    (DQCoh.affineEquiv S).functor

/-- The right adjoint is derived coextension of scalars transported by the affine equivalences. -/
lemma affinePushforwardRightAdjoint_def :
    affinePushforwardRightAdjoint φ =
      (DQCoh.affineEquiv R).inverse ⋙ (ModuleCat.coextendScalars φ.hom).rightDerivedFunctor ⋙
        (DQCoh.affineEquiv S).functor := (rfl)

/-- The right adjoint acts on objects by derived coextension in the affine model. -/
lemma affinePushforwardRightAdjoint_obj (K : (DQCoh (Spec R)).FullSubcategory) :
    (affinePushforwardRightAdjoint φ).obj K =
      (DQCoh.affineEquiv S).functor.obj
        ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.obj
          ((DQCoh.affineEquiv R).inverse.obj K)) := (rfl)

/-- On morphisms the affine right adjoint applies derived coextension in the affine model. -/
lemma affinePushforwardRightAdjoint_map {K L : (DQCoh (Spec R)).FullSubcategory} (f : K ⟶ L) :
    (affinePushforwardRightAdjoint φ).map f =
      eqToHom (affinePushforwardRightAdjoint_obj φ K) ≫
        (DQCoh.affineEquiv S).functor.map
          ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.map
            ((DQCoh.affineEquiv R).inverse.map f)) ≫
        eqToHom (affinePushforwardRightAdjoint_obj φ L).symm := by
  -- Internally the object transports are identities; ordinary imports use the explicit formula.
  rw [show eqToHom (affinePushforwardRightAdjoint_obj φ K) = 𝟙 _ from (rfl),
    show eqToHom (affinePushforwardRightAdjoint_obj φ L).symm = 𝟙 _ from (rfl)]
  exact (Category.id_comp _ |>.trans (Category.comp_id _)).symm

/-- Under the inverse affine equivalence, the right adjoint is derived coextension of scalars. -/
def affinePushforwardRightAdjointCompInverseIso :
    affinePushforwardRightAdjoint φ ⋙ (DQCoh.affineEquiv S).inverse ≅
      (DQCoh.affineEquiv R).inverse ⋙ (ModuleCat.coextendScalars φ.hom).rightDerivedFunctor :=
  Iso.compInverseIso (H := DQCoh.affineEquiv S) (Functor.associator _ _ _).symm

private lemma affinePushforwardRightAdjoint_inverseObj_transport
    (K : (DQCoh (Spec R)).FullSubcategory) :
    eqToHom (congrArg (DQCoh.affineEquiv S).inverse.obj (affinePushforwardRightAdjoint_obj φ K)) =
      𝟙 _ := (rfl)

/-- The forward affine comparison is the inverse component of the equivalence unit,
transported along the object formula for the right adjoint. -/
@[simp]
lemma affinePushforwardRightAdjointCompInverseIso_hom_app (K : (DQCoh (Spec R)).FullSubcategory) :
    (affinePushforwardRightAdjointCompInverseIso φ).hom.app K =
      eqToHom (congrArg (DQCoh.affineEquiv S).inverse.obj (affinePushforwardRightAdjoint_obj φ K)) ≫
        (DQCoh.affineEquiv S).unitIso.inv.app
          ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.obj
            ((DQCoh.affineEquiv R).inverse.obj K)) := by
  simp only [affinePushforwardRightAdjointCompInverseIso, Iso.compInverseIso, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, Category.comp_id, affinePushforwardRightAdjoint_inverseObj_transport]
  let M := (ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.obj
    ((DQCoh.affineEquiv R).inverse.obj K)
  let e := DQCoh.affineEquiv S
  -- The whiskered associator component is the inverse functor applied to an identity.
  change e.inverse.map (𝟙 (e.functor.obj M)) ≫ e.unitIso.inv.app M = 𝟙 _ ≫ e.unitIso.inv.app M
  exact congrArg (· ≫ e.unitIso.inv.app M) (e.inverse.map_id (e.functor.obj M))

/-- The inverse affine comparison is the component of the equivalence unit followed by
the transport back to the right adjoint's object. -/
@[simp]
lemma affinePushforwardRightAdjointCompInverseIso_inv_app (K : (DQCoh (Spec R)).FullSubcategory) :
    (affinePushforwardRightAdjointCompInverseIso φ).inv.app K =
      (DQCoh.affineEquiv S).unitIso.hom.app
        ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.obj
          ((DQCoh.affineEquiv R).inverse.obj K)) ≫
        eqToHom (congrArg (DQCoh.affineEquiv S).inverse.obj
          (affinePushforwardRightAdjoint_obj φ K)).symm := by
  apply (cancel_mono ((affinePushforwardRightAdjointCompInverseIso φ).hom.app K)).1
  rw [Iso.inv_hom_id_app, affinePushforwardRightAdjointCompInverseIso_hom_app]
  simp [Category.assoc]

/-- The adjunction between affine total direct image and derived coextension of scalars. -/
def affinePushforwardRightAdjointAdjunction :
    (Spec.map φ).totalDirectImageDQCoh ⊣ affinePushforwardRightAdjoint φ :=
  ((DQCoh.affineEquiv S).symm.toAdjunction.comp
    ((ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom).comp
      (DQCoh.affineEquiv R).toAdjunction)).ofNatIsoLeft (affineEquivTotalDirectImageIso φ)

instance : (affinePushforwardRightAdjoint φ).CommShift ℤ :=
  (affinePushforwardRightAdjointAdjunction φ).rightAdjointCommShift ℤ

instance : (affinePushforwardRightAdjointAdjunction φ).CommShift ℤ :=
  (affinePushforwardRightAdjointAdjunction φ).commShift_of_leftAdjoint ℤ

instance : (affinePushforwardRightAdjoint φ).IsTriangulated :=
  (affinePushforwardRightAdjointAdjunction φ).isTriangulated_rightAdjoint

/-- The counit of the affine pushforward adjunction (the affine trace). -/
def affineTrace : affinePushforwardRightAdjoint φ ⋙ (Spec.map φ).totalDirectImageDQCoh ⟶ 𝟭 _ :=
  (affinePushforwardRightAdjointAdjunction φ).counit

instance : NatTrans.CommShift (affineTrace φ) ℤ :=
  inferInstanceAs (NatTrans.CommShift (affinePushforwardRightAdjointAdjunction φ).counit ℤ)

/-- The counit of the affine adjunction is its trace. -/
@[simp]
lemma affinePushforwardRightAdjointAdjunction_counit :
    (affinePushforwardRightAdjointAdjunction φ).counit = affineTrace φ := (rfl)

/-- The affine trace is the module counit transported through the affine derived equivalences.
On a K-injective representative the module counit is induced by evaluation at `1`. -/
lemma affineTrace_app (K : (DQCoh (Spec R)).FullSubcategory) :
    let eR := DQCoh.affineEquiv R
    let h := ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom
    let M := eR.inverse.obj K
    (affineTrace φ).app K =
      (affineEquivTotalDirectImageIso φ).inv.app ((affinePushforwardRightAdjoint φ).obj K) ≫
        ((ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙ eR.functor).map
          ((affinePushforwardRightAdjointCompInverseIso φ).hom.app K) ≫
        eR.functor.map (h.counit.app M) ≫ eR.counitIso.hom.app K := by
  dsimp only
  rw [affinePushforwardRightAdjointCompInverseIso_hom_app,
    affinePushforwardRightAdjoint_inverseObj_transport]
  simp [affineTrace, affinePushforwardRightAdjointAdjunction, affinePushforwardRightAdjoint,
    Adjunction.ofNatIsoLeft, Adjunction.comp_counit_app, Functor.comp_map]

/-- After the affine comparison, the trace in the ambient derived category is the image
of the module counit. In particular the comparison can be computed on a cochain representative
by `derivedTildeRestrictScalarsIsoTotalDirectImage_hom_app_Q_obj`. -/
lemma comp_ι_map_affineTrace_app (K : (DQCoh (Spec R)).FullSubcategory) :
    let eR := DQCoh.affineEquiv R
    let eS := DQCoh.affineEquiv S
    let h := ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom
    let M := eR.inverse.obj K
    let L := (affinePushforwardRightAdjoint φ).obj K
    (DQCoh.affineEquivFunctorIso R).hom.app
      ((ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.obj (eS.inverse.obj L)) ≫
      (derivedTildeRestrictScalarsIsoTotalDirectImage φ).hom.app (eS.inverse.obj L) ≫
      (Spec.map φ).totalDirectImage.map ((DQCoh.affineEquivFunctorIso S).inv.app
        (eS.inverse.obj L)) ≫
      (Spec.map φ).totalDirectImage.map ((DQCoh (Spec S)).ι.map (eS.counitIso.hom.app L)) ≫
      (Spec.map φ).totalDirectImageDQCohCompιIso.inv.app L ≫
      (DQCoh (Spec R)).ι.map ((affineTrace φ).app K) =
      (DQCoh (Spec R)).ι.map
        (((ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙ eR.functor).map
          ((affinePushforwardRightAdjointCompInverseIso φ).hom.app K) ≫
          eR.functor.map (h.counit.app M) ≫
          eR.counitIso.hom.app K) := by
  dsimp only
  have hh := affineEquivTotalDirectImageIso_hom_app φ ((affinePushforwardRightAdjoint φ).obj K)
  have he := congrArg (fun m ↦ m ≫
    (Spec.map φ).totalDirectImageDQCohCompιIso.inv.app ((affinePushforwardRightAdjoint φ).obj K) ≫
      (DQCoh (Spec R)).ι.map ((affineTrace φ).app K)) hh
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc] at he
  rw [← he, ← Functor.map_comp, affineTrace_app]
  simp only [Functor.map_comp, Iso.hom_inv_id_app_assoc]

local notation "L" => ModuleCat.restrictScalars φ.hom
local notation "G" => ModuleCat.coextendScalars φ.hom

private lemma affineTrace_app_of_counit_eq (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (δ : (L).mapDerivedCategory.obj ((G).rightDerivedFunctor.obj (Q.obj I)) ⟶ Q.obj I)
    (hδ : (ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom).counit.app (Q.obj I) = δ) :
    let eR := DQCoh.affineEquiv R
    let K := eR.functor.obj (Q.obj I)
    (affineTrace φ).app K =
      (affineEquivTotalDirectImageIso φ).inv.app ((affinePushforwardRightAdjoint φ).obj K) ≫
        ((L).mapDerivedCategory ⋙ eR.functor).map
          ((affinePushforwardRightAdjointCompInverseIso φ).hom.app K) ≫
        eR.functor.map ((L).mapDerivedCategory.map
          ((G).rightDerivedFunctor.map (eR.unitIso.inv.app (Q.obj I))) ≫ δ ≫
          eR.unitIso.hom.app (Q.obj I)) ≫ eR.counitIso.hom.app K := by
  dsimp only
  rw [affineTrace_app]
  let e := (DQCoh.affineEquiv R).unitIso.symm.app (Q.obj I)
  have hn := ((ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom).counit.naturality_2 e).symm
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hn
  have hc : (ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom).counit.app
      ((DQCoh.affineEquiv R).inverse.obj ((DQCoh.affineEquiv R).functor.obj (Q.obj I))) =
      (L).mapDerivedCategory.map ((G).rightDerivedFunctor.map e.hom) ≫ δ ≫ e.inv := by
    simpa only [hδ] using hn
  rw [hc]
  simp only [e, Iso.app_hom, Iso.app_inv, Iso.symm_hom, Iso.symm_inv]

/-- If the degreewise comparison is invertible, the affine trace on a module complex is induced
by a cochain map given in every degree by evaluation at `1`. -/
lemma affineTrace_app_Q_obj
    (I : CochainComplex (ModuleCat.{u} R) ℤ) [IsIso ((G).rightDerivedFunctorUnit.app I)] :
    let eR := DQCoh.affineEquiv R
    let K := eR.functor.obj (Q.obj I)
    (affineTrace φ).app K =
      (affineEquivTotalDirectImageIso φ).inv.app ((affinePushforwardRightAdjoint φ).obj K) ≫
        ((L).mapDerivedCategory ⋙ eR.functor).map
          ((affinePushforwardRightAdjointCompInverseIso φ).hom.app K) ≫
        eR.functor.map ((L).mapDerivedCategory.map
          ((G).rightDerivedFunctor.map (eR.unitIso.inv.app (Q.obj I))) ≫
          (L).mapDerivedCategory.map (inv ((G).rightDerivedFunctorUnit.app I)) ≫
          (L).mapDerivedCategoryFactors.hom.app (((G).mapHomologicalComplex shape).obj I) ≫
          Q.map (((ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ.hom).mapHomologicalComplex
            shape).counit.app I) ≫ eR.unitIso.hom.app (Q.obj I)) ≫ eR.counitIso.hom.app K := by
  simpa only [Category.assoc] using affineTrace_app_of_counit_eq φ I _
    ((ModuleCat.restrictCoextendScalarsAdj φ.hom).mapDerivedCategoryAdjunction_counit_app_Q_obj I)

end TauCeti.AlgebraicGeometry.Coherent
