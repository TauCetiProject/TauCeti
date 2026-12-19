/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.CoextendScalars
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward

/-!
# The right adjoint of derived direct image between affine schemes

Under the affine derived equivalences, `R(Spec φ)_*` on complexes with quasi-coherent cohomology
is restriction of scalars along `φ : R ⟶ S`. Its right adjoint is obtained by transporting total
right derived coextension of scalars through the same equivalences. For finite morphisms between
affine schemes, the right adjoint is the affine finite duality functor, and its counit is the trace.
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

private def pushforwardComparison :
    (push).mapHomologicalComplex shape ⋙ Q ⟶ Q ⋙ (Spec.map φ).totalDirectImage :=
  let e := Functor.isoWhiskerLeft ((push).mapHomologicalComplex shape)
    (quotientCompQhIso (Spec R).Modules).symm
  let e' := Functor.isoWhiskerRight ((push).mapHomotopyCategoryFactors shape).symm Qh
  let e'' := Functor.isoWhiskerRight (quotientCompQhIso (Spec S).Modules)
    (Spec.map φ).totalDirectImage
  e.hom ≫ (Functor.associator _ _ _).inv ≫ e'.hom ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (push).rightDerivedFunctorUnith ≫ (Functor.associator _ _ _).inv ≫ e''.hom

omit [HasDerivedCategory.{a} (ModuleCat.{u} R)] [HasDerivedCategory.{b} (ModuleCat.{u} S)] in
private theorem isIso_pushforwardComparison_app
    (P : CochainComplex (Spec S).Modules ℤ) (hP : ∀ n, (P.X n).IsQuasicoherent) :
    IsIso ((pushforwardComparison φ).app P) := by
  obtain ⟨I, p, hp, hI⟩ := TauCeti.HasKInjectiveResolutions.exists_quasiIso_isKInjective P
  have hq := (Spec.map φ).quasiIso_map_pushforward_of_isKInjective hP p
  have : IsIso ((pushforwardComparison φ).app I) := by
    have : CochainComplex.IsKInjective
        ((HomotopyCategory.quotient (Spec S).Modules shape).obj I).as := hI
    dsimp only [pushforwardComparison, NatTrans.comp_app, Functor.whiskerLeft_app]
    infer_instance
  have h := (pushforwardComparison φ).naturality p
  have : IsIso ((pushforwardComparison φ).app P ≫ (Q ⋙ (Spec.map φ).totalDirectImage).map p) := by
    rw [← h]
    dsimp only [Functor.comp_map]
    infer_instance
  have : IsIso ((Q ⋙ (Spec.map φ).totalDirectImage).map p) := by
    dsimp only [Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Q ⋙ (Spec.map φ).totalDirectImage).map p)

/-- The derived direct image of an associated complex is the associated complex of its
restriction of scalars. -/
def derivedTildeRestrictScalarsIsoTotalDirectImage :
    (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙ (tildeR).mapDerivedCategory ≅
      (tildeS).mapDerivedCategory ⋙ (Spec.map φ).totalDirectImage := by
  let q := Q (C := ModuleCat.{u} S)
  let qR := Q (C := (Spec R).Modules)
  let F := (tildeS).mapHomologicalComplex shape
  haveI (P : CochainComplex (ModuleCat.{u} S) ℤ) :
      IsIso ((Functor.whiskerLeft F (pushforwardComparison φ)).app P) :=
    isIso_pushforwardComparison_app φ (F.obj P) fun n ↦
      inferInstanceAs (((tildeS).obj (P.X n)).IsQuasicoherent)
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft F (pushforwardComparison φ))
  let e := (Functor.associator q (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory
      (tildeR).mapDerivedCategory).symm ≪≫
    Functor.isoWhiskerRight (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors
      (tildeR).mapDerivedCategory ≪≫
    Functor.associator ((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex shape) Q
      (tildeR).mapDerivedCategory ≪≫
    Functor.isoWhiskerLeft _ (tildeR).mapDerivedCategoryFactors
  let e' := Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso (tildeRestrictScalarsNatIso φ) shape ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (tildeS ⋙ push)) shape).symm) qR
  let e'' := Functor.associator F ((push).mapHomologicalComplex shape) qR ≪≫
    asIso (Functor.whiskerLeft F (pushforwardComparison φ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tildeS).mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _
  exact Localization.liftNatIso q (HomologicalComplex.quasiIso (ModuleCat.{u} S) shape)
    _ _ _ _ (e ≪≫ (Functor.associator _ _ _).symm ≪≫ e' ≪≫ e'')

/-- The total direct image between affine schemes restricted to quasi-coherent cohomology. -/
def affineTotalDirectImage :
    (DQCoh (Spec S)).FullSubcategory ⥤ (DQCoh (Spec R)).FullSubcategory :=
  (DQCoh (Spec R)).lift ((DQCoh (Spec S)).ι ⋙ (Spec.map φ).totalDirectImage)
    fun K ↦ (Spec.map φ).totalDirectImage_mem_DQCoh K.property

/-- Under the affine derived equivalences, the total direct image is restriction of scalars. -/
def affineEquivTotalDirectImageIso :
    (DQCoh.affineEquiv S).inverse ⋙ (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙
      (DQCoh.affineEquiv R).functor ≅
      affineTotalDirectImage φ := by
  let eS := DQCoh.affineEquiv S
  let P := DQCoh (Spec R)
  refine (P.fullyFaithfulι.whiskeringRight _).preimageIso ?_
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft eS.inverse (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft eS.inverse
      (Functor.isoWhiskerLeft (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory
        (DQCoh.affineEquivFunctorIso R)) ≪≫
    Functor.isoWhiskerLeft eS.inverse (derivedTildeRestrictScalarsIsoTotalDirectImage φ) ≪≫
    Functor.isoWhiskerLeft eS.inverse (Functor.isoWhiskerRight
      (DQCoh.affineEquivFunctorIso S).symm (Spec.map φ).totalDirectImage) ≪≫
    Functor.isoWhiskerLeft eS.inverse (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight eS.counitIso _ ≪≫ Functor.leftUnitor _

/-- The right adjoint to affine total direct image, in particular for finite morphisms. -/
abbrev affinePushforwardRightAdjoint :
    (DQCoh (Spec R)).FullSubcategory ⥤ (DQCoh (Spec S)).FullSubcategory :=
  (DQCoh.affineEquiv R).inverse ⋙ (ModuleCat.coextendScalars φ.hom).rightDerivedFunctor ⋙
    (DQCoh.affineEquiv S).functor

/-- The adjunction between affine total direct image and derived coextension of scalars. -/
def affinePushforwardRightAdjointAdjunction :
    affineTotalDirectImage φ ⊣ affinePushforwardRightAdjoint φ :=
  ((DQCoh.affineEquiv S).symm.toAdjunction.comp
    ((ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom).comp
      (DQCoh.affineEquiv R).toAdjunction)).ofNatIsoLeft (affineEquivTotalDirectImageIso φ)

/-- The counit of the affine pushforward adjunction, giving the trace for finite morphisms. -/
def affineTrace : affinePushforwardRightAdjoint φ ⋙ affineTotalDirectImage φ ⟶ 𝟭 _ :=
  (affinePushforwardRightAdjointAdjunction φ).counit

/-- The affine trace is the module counit transported through the affine derived equivalences.
On a K-injective representative the module counit is induced by evaluation at `1`. -/
lemma affineTrace_app (K : (DQCoh (Spec R)).FullSubcategory) :
    let eR := DQCoh.affineEquiv R
    let eS := DQCoh.affineEquiv S
    let h := ModuleCat.derivedRestrictCoextendScalarsAdj φ.hom
    let M := eR.inverse.obj K
    (affineTrace φ).app K =
      (affineEquivTotalDirectImageIso φ).inv.app ((affinePushforwardRightAdjoint φ).obj K) ≫
        ((ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙ eR.functor).map
          (eS.unitIso.inv.app ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.obj M)) ≫
        eR.functor.map (h.counit.app M) ≫ eR.counitIso.hom.app K := by
  simp [affineTrace, affinePushforwardRightAdjointAdjunction, Adjunction.ofNatIsoLeft,
    Adjunction.comp_counit_app]

end TauCeti.AlgebraicGeometry.Coherent
