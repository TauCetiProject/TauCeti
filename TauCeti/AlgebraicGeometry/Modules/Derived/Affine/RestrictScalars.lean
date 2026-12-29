/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward

/-!
# Total direct image along a morphism of affine schemes

For a ring map `φ : R ⟶ S`, total direct image along `Spec φ : Spec S ⟶ Spec R` is derived
restriction of scalars: `R(Spec φ)_* (K~) ≅ (K_R)~` for every complex `K` of `S`-modules
(`TauCeti.AlgebraicGeometry.Coherent.totalDirectImageSpecMapIso`). Restriction of scalars is exact,
so it induces a functor `D(S) ⥤ D(R)` termwise. The comparison comes from the natural isomorphism
`(M_R)~ ≅ (Spec φ)_* M~` of module sheaves
(`TauCeti.AlgebraicGeometry.tildeRestrictScalarsNatIsoPushforward`), since the total direct image
of a complex with quasi-coherent terms along an affine morphism is computed termwise
(`AlgebraicGeometry.Scheme.Hom.isIso_rightDerivedFunctorUnith_pushforward`). On the class of a
complex it is the termwise identification
(`TauCeti.AlgebraicGeometry.Coherent.totalDirectImageSpecMapIso_hom_app_fac`).

Under the equivalences `DQCoh.affineEquiv` between derived categories of modules and complexes
with quasi-coherent cohomology, total direct image on `D_QCoh` is therefore derived restriction of
scalars (`TauCeti.AlgebraicGeometry.Coherent.totalDirectImageDQCohSpecMapIso`).

## References

* [Stacks Project, Lemma 36.3.5](https://stacks.math.columbia.edu/tag/06Z0), the affine equivalence.
* [Stacks Project, Section 48.3](https://stacks.math.columbia.edu/tag/0A9D), where the right adjoint
  of total direct image along a morphism of affine schemes is computed through this
  identification.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Functor

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w₁ w₂ w₃ w₄ u

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)
  [HasDerivedCategory.{w₁} (ModuleCat.{u} R)] [HasDerivedCategory.{w₂} (ModuleCat.{u} S)]
  [HasDerivedCategory.{w₃} (Spec R).Modules] [HasDerivedCategory.{w₄} (Spec S).Modules]

/-- On the associated sheaf of a complex of modules, the comparison from the termwise direct image
along `Spec φ` to the total direct image is an isomorphism, since the terms are quasi-coherent. -/
private instance (K : HomotopyCategory (ModuleCat.{u} S) (.up ℤ)) :
    IsIso ((Scheme.Modules.pushforward (Spec.map φ)).rightDerivedFunctorUnith.app
      (((tilde.functor S).mapHomotopyCategory (.up ℤ)).obj K)) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact (Spec.map φ).isIso_rightDerivedFunctorUnith_pushforward fun n ↦
    inferInstanceAs ((tilde.functor S).obj (K.X n)).IsQuasicoherent

/-- The comparison `R(Spec φ)_* (K~) ≅ (K_R)~` on the homotopy category: the total direct image of
`K~` is the termwise direct image, which is the associated sheaf of `K` regarded as a complex of
`R`-modules. -/
private def totalDirectImageSpecMapIsoAux :
    Qh ⋙ (tilde.functor S).mapDerivedCategory ⋙ (Spec.map φ).totalDirectImage ≅
      Qh ⋙ (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙
        (tilde.functor R).mapDerivedCategory :=
  have (K : HomotopyCategory (ModuleCat.{u} S) (.up ℤ)) : IsIso ((whiskerLeft
      ((tilde.functor S).mapHomotopyCategory (.up ℤ))
      (Scheme.Modules.pushforward (Spec.map φ)).rightDerivedFunctorUnith).app K) :=
    inferInstanceAs (IsIso ((Scheme.Modules.pushforward (Spec.map φ)).rightDerivedFunctorUnith.app
      (((tilde.functor S).mapHomotopyCategory (.up ℤ)).obj K)))
  have : IsIso (whiskerLeft ((tilde.functor S).mapHomotopyCategory (.up ℤ))
      (Scheme.Modules.pushforward (Spec.map φ)).rightDerivedFunctorUnith) :=
    NatIso.isIso_of_isIso_app _
  (associator _ _ _).symm ≪≫
    isoWhiskerRight (tilde.functor S).mapDerivedCategoryFactorsh _ ≪≫ associator _ _ _ ≪≫
    (asIso (whiskerLeft ((tilde.functor S).mapHomotopyCategory (.up ℤ))
      (Scheme.Modules.pushforward (Spec.map φ)).rightDerivedFunctorUnith)).symm ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (mapHomotopyCategoryCompIso
      (TauCeti.AlgebraicGeometry.tildeRestrictScalarsNatIsoPushforward φ).symm (.up ℤ) ≪≫
      (mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).symm) Qh ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft _ (tilde.functor R).mapDerivedCategoryFactorsh.symm ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (ModuleCat.restrictScalars φ.hom).mapDerivedCategoryFactorsh.symm _ ≪≫
    associator _ _ _

/-- **Total direct image along a morphism of affine schemes.** For a ring map `φ : R ⟶ S` and a
complex `K` of `S`-modules, `R(Spec φ)_* (K~) ≅ (K_R)~`, naturally in `K ∈ D(S)`: total direct
image along `Spec φ` corresponds to the exact functor of restriction of scalars. It is induced by
the identification `(M_R)~ ≅ (Spec φ)_* M~` of module sheaves, the total direct image of a complex
with quasi-coherent terms along the affine morphism `Spec φ` being its termwise direct image. -/
def totalDirectImageSpecMapIso :
    (tilde.functor S).mapDerivedCategory ⋙ (Spec.map φ).totalDirectImage ≅
      (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙
        (tilde.functor R).mapDerivedCategory :=
  Localization.liftNatIso Qh (HomotopyCategory.quasiIso _ (.up ℤ)) _ _ _ _
    (totalDirectImageSpecMapIsoAux φ)

/-- On the class of a complex `K` of `S`-modules, `R(Spec φ)_* (K~) ≅ (K_R)~` is the termwise
identification `(Spec φ)_* (Kⁿ)~ ≅ (Kⁿ_R)~`, up to the comparison
`(Spec φ)_* (K~) ⟶ R(Spec φ)_* (K~)` of the total direct image and the identifications of the
derived functors of exact functors on complexes. -/
@[reassoc]
lemma totalDirectImageSpecMapIso_hom_app_fac (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    (Scheme.Modules.pushforward (Spec.map φ)).rightDerivedFunctorUnith.app
        ((HomotopyCategory.quotient _ _).obj (((tilde.functor S).mapHomologicalComplex _).obj K)) ≫
      (Spec.map φ).totalDirectImage.map
        ((tilde.functor S).mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj K)) ≫
      (totalDirectImageSpecMapIso φ).hom.app (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
      (tilde.functor R).mapDerivedCategory.map
        ((ModuleCat.restrictScalars φ.hom).mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient _ _).obj K)) ≫
      (tilde.functor R).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient _ _).obj
          (((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex _).obj K)) =
    Qh.map ((HomotopyCategory.quotient _ _).map ((NatIso.mapHomologicalComplex
      (TauCeti.AlgebraicGeometry.tildeRestrictScalarsNatIsoPushforward φ) _).inv.app K)) := by
  rw [totalDirectImageSpecMapIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  simp only [comp_obj, mapHomotopyCategory_obj, Localization.Lifting.compLeft_iso, Iso.refl_hom,
    NatTrans.id_app, totalDirectImageSpecMapIsoAux, isoWhiskerRight_trans, Iso.trans_assoc,
    Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, asIso_inv, isoWhiskerLeft_hom,
    NatTrans.comp_app, associator_inv_app, whiskerRight_app, associator_hom_app,
    NatIso.isIso_inv_app, whiskerLeft_app, mapHomotopyCategoryCompIso_hom_app_quotient_obj,
    mapHomotopyCategoryCompIso_inv_app_quotient_obj, Category.comp_id, Category.id_comp,
    Iso.refl_inv, Category.assoc, Iso.inv_hom_id_app_map_assoc]
  -- The class of `K` in the homotopy category has `K` itself as underlying complex.
  erw [IsIso.hom_inv_id_assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← Qh.map_comp, ← Functor.map_comp]
  -- Both sides are the class of the termwise inverse of `tildeRestrictScalarsNatIsoPushforward`:
  -- `mapHomologicalComplexCompIso` is by definition `NatIso.mapHomologicalComplex`, and the
  -- comparison built from `Iso.refl` is termwise the identity, so `congr` closes it by `rfl`.
  congr 2

/-- **Total direct image on `D_QCoh` of affine schemes.** Under the equivalences
`DQCoh.affineEquiv`, total direct image `D_QCoh(𝒪_{Spec S}) ⥤ D_QCoh(𝒪_{Spec R})` along `Spec φ`
is derived restriction of scalars `D(S) ⥤ D(R)`. -/
def totalDirectImageDQCohSpecMapIso :
    (DQCoh.affineEquiv S).functor ⋙ (Spec.map φ).totalDirectImageDQCoh ≅
      (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙ (DQCoh.affineEquiv R).functor :=
  fullyFaithfulCancelRight (DQCoh (Spec R)).ι
    (associator _ _ _ ≪≫ isoWhiskerLeft _ ((DQCoh (Spec R)).liftCompιIso _ _) ≪≫
      (associator _ _ _).symm ≪≫ isoWhiskerRight (DQCoh.affineEquivFunctorIso S) _ ≪≫
      totalDirectImageSpecMapIso φ ≪≫
      isoWhiskerLeft _ (DQCoh.affineEquivFunctorIso R).symm ≪≫ (associator _ _ _).symm)

/-- Under the inclusion of `D_QCoh`, the comparison of `totalDirectImageDQCohSpecMapIso` is that of
`totalDirectImageSpecMapIso`, up to the identifications `DQCoh.affineEquivFunctorIso` of the
functors of the affine equivalences with the functors induced by `M ↦ M~`. -/
@[simp]
lemma totalDirectImageDQCohSpecMapIso_hom_app_hom (M : DerivedCategory (ModuleCat.{u} S)) :
    ((totalDirectImageDQCohSpecMapIso φ).hom.app M).hom =
      (Spec.map φ).totalDirectImage.map ((DQCoh.affineEquivFunctorIso S).hom.app M) ≫
        (totalDirectImageSpecMapIso φ).hom.app M ≫
        (DQCoh.affineEquivFunctorIso R).inv.app
          ((ModuleCat.restrictScalars φ.hom).mapDerivedCategory.obj M) := by
  rw [← ObjectProperty.ι_map (DQCoh (Spec R)), totalDirectImageDQCohSpecMapIso,
    fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
  simp [ObjectProperty.liftCompιIso]

end TauCeti.AlgebraicGeometry.Coherent
