/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Pullback.Stalk
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Pullback of exterior powers of modules on schemes

For a morphism of schemes `f : X ⟶ Y`, `Scheme.Modules.pullbackExteriorPowerComparison f n` is the
canonical natural map `f^* (⋀ⁿ M) ⟶ ⋀ⁿ (f^* M)`, the scheme case of
`SheafOfModules.pullbackExteriorPowerComparison`. It is characterized by its transpose
under the pullback--pushforward adjunction and is an isomorphism at every module in every degree
(`Scheme.Modules.pullbackExteriorPowerIso`).
In degree one it is the identity under the degree-one identifications, and in degree zero it is
the identification `f^* 𝒪_Y ≅ 𝒪_X` of `SheafOfModules.pullbackObjUnitToUnit`.

For a ring map `φ : R ⟶ S`, pullback along `Spec φ` commutes with exterior powers of the
sheaf associated with any `R`-module. The comparison is natural in the module and does not
require flatness, finite presentation, or local freeness. It combines the affine computation
of exterior powers with the identification of pullback with extension of scalars.

The affine calculation includes finite projective modules and therefore the affine charts of
finite locally free sheaves. The forward component is the composite of the existing affine
comparisons and the scalar-extension map, whose value on a decomposable wedge is explicit in
`TauCeti.extendScalarsExteriorPowerIso_hom_tmul_mk`.

## References

* The Stacks Project, Lemma 10.13.6 (Tag 0C6F).
* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 (e).
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Pullback along a morphism of affine spectra commutes with exterior powers of associated
sheaves, naturally in the module, for any ring map. -/
def tildePullbackExteriorPowerIso (n : ℕ) :
    tilde.functor R ⋙ SheafOfModules.exteriorPower (Spec R).sheaf n ⋙
        Scheme.Modules.pullback (Spec.map φ) ≅
      tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ⋙
        SheafOfModules.exteriorPower (Spec S).sheaf n :=
  Functor.isoWhiskerRight (tildeExteriorPowerNatIso (R := R) n).symm
      (Scheme.Modules.pullback (Spec.map φ)) ≪≫
    Functor.isoWhiskerLeft (ModuleCat.exteriorPower.functor R n)
      (tildeFunctorCompPullbackIso φ) ≪≫
    Functor.isoWhiskerRight (TauCeti.extendScalarsExteriorPowerNatIso.{u, u, u} φ.hom n)
      (tilde.functor S) ≪≫
    Functor.isoWhiskerLeft (ModuleCat.extendScalars φ.hom)
      (tildeExteriorPowerNatIso (R := S) n) ≪≫
    Functor.isoWhiskerRight (tildeFunctorCompPullbackIso φ).symm
      (SheafOfModules.exteriorPower (Spec S).sheaf n)

/-- The affine pullback comparison is the scalar-extension comparison transported through
`tildeExteriorPowerIso` and `tildeFunctorCompPullbackIso`. -/
@[simp]
theorem tildePullbackExteriorPowerIso_hom_app (n : ℕ) (M : ModuleCat.{u} R) :
    (tildePullbackExteriorPowerIso φ n).hom.app M =
      (Scheme.Modules.pullback (Spec.map φ)).map (tildeExteriorPowerIso n M).inv ≫
        (tildeFunctorCompPullbackIso φ).hom.app (M.exteriorPower n) ≫
        tilde.map (TauCeti.extendScalarsExteriorPowerIso.{u, u, u} φ.hom n M).hom ≫
        (tildeExteriorPowerIso n ((ModuleCat.extendScalars φ.hom).obj M)).hom ≫
        (SheafOfModules.exteriorPower (Spec S).sheaf n).map
          ((tildeFunctorCompPullbackIso φ).inv.app M) := by
  simp only [tildePullbackExteriorPowerIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.symm_hom, tildeExteriorPowerNatIso_inv_app,
    TauCeti.extendScalarsExteriorPowerNatIso_hom_app]
  -- The last two whiskered comparisons have endpoints identified through composite
  -- functors; `erw` crosses those functor-object wrappers before computing components.
  erw [Iso.trans_hom, NatTrans.comp_app]
  simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    tildeExteriorPowerNatIso_hom_app]
  erw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom]
  rfl

/-- The inverse affine pullback comparison reverses the affine and scalar-extension
comparisons. -/
@[simp]
theorem tildePullbackExteriorPowerIso_inv_app (n : ℕ) (M : ModuleCat.{u} R) :
    (tildePullbackExteriorPowerIso φ n).inv.app M =
      (SheafOfModules.exteriorPower (Spec S).sheaf n).map
          ((tildeFunctorCompPullbackIso φ).hom.app M) ≫
        (tildeExteriorPowerIso n ((ModuleCat.extendScalars φ.hom).obj M)).inv ≫
        tilde.map (TauCeti.extendScalarsExteriorPowerIso.{u, u, u} φ.hom n M).inv ≫
        (tildeFunctorCompPullbackIso φ).inv.app (M.exteriorPower n) ≫
        (Scheme.Modules.pullback (Spec.map φ)).map (tildeExteriorPowerIso n M).hom := by
  simp only [tildePullbackExteriorPowerIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.symm_inv, tildeExteriorPowerNatIso_hom_app,
    TauCeti.extendScalarsExteriorPowerNatIso_inv_app]
  -- As in the forward formula, expose components across the composite-functor wrappers.
  erw [Iso.trans_inv, NatTrans.comp_app]
  simp only [Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    tildeExteriorPowerNatIso_inv_app]
  erw [Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Iso.symm_inv]
  erw [Category.assoc]

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The canonical comparison `f^* (⋀ⁿ M) ⟶ ⋀ⁿ (f^* M)` for modules on schemes:
`SheafOfModules.pullbackExteriorPowerComparison` along `f.toRingCatSheafHom`. -/
def pullbackExteriorPowerComparison (n : ℕ) :
    SheafOfModules.exteriorPower Y.sheaf n ⋙ pullback f ⟶
      pullback f ⋙ SheafOfModules.exteriorPower X.sheaf n :=
  SheafOfModules.pullbackExteriorPowerComparison (pullbackPushforwardAdjunction f) n

/-- The scheme comparison is the sheaf comparison for the scheme pullback adjunction. -/
theorem pullbackExteriorPowerComparison_eq (n : ℕ) :
    pullbackExteriorPowerComparison f n =
      SheafOfModules.pullbackExteriorPowerComparison (pullbackPushforwardAdjunction f) n :=
  (rfl)

/-- The canonical exterior-power pullback comparison for modules on schemes is a natural
isomorphism in every degree. -/
instance isIso_pullbackExteriorPowerComparison (n : ℕ) :
    IsIso (pullbackExteriorPowerComparison f n) := by
  rw [pullbackExteriorPowerComparison_eq]
  exact SheafOfModules.isIso_pullbackExteriorPowerComparison f.toRingCatSheafHom n

/-- The component of the canonical exterior-power comparison at any scheme module is
an isomorphism. -/
instance isIso_pullbackExteriorPowerComparison_app (n : ℕ) (M : Y.Modules) :
    IsIso ((pullbackExteriorPowerComparison f n).app M) :=
  NatIso.isIso_app_of_isIso (pullbackExteriorPowerComparison f n) M

/-- The canonical isomorphism `f^* (⋀ⁿ M) ≅ ⋀ⁿ (f^* M)` of `𝒪_X`-modules, the component at `M` of
`pullbackExteriorPowerComparison`. The component itself has as source and target the values of the
composite functors `SheafOfModules.exteriorPower Y.sheaf n ⋙ pullback f` and
`pullback f ⋙ SheafOfModules.exteriorPower X.sheaf n`, on which instance search does not find
quasicoherence; this isomorphism is stated between the values of `pullback f` and `exteriorPower n`
in turn. -/
def pullbackExteriorPowerIso (n : ℕ) (M : Y.Modules) :
    (pullback f).obj ((exteriorPower n).obj M) ≅ (exteriorPower n).obj ((pullback f).obj M) :=
  @asIso _ _ _ _ ((pullbackExteriorPowerComparison f n).app M)
    (isIso_pullbackExteriorPowerComparison_app f n M)

@[simp]
theorem pullbackExteriorPowerIso_hom (n : ℕ) (M : Y.Modules) :
    (M.pullbackExteriorPowerIso f n).hom = (pullbackExteriorPowerComparison f n).app M :=
  (rfl)

/-- The mate of the scheme comparison under the pullback--pushforward adjunction is the
pushforward comparison along `f.toRingCatSheafHom`. -/
-- Not a simp lemma: `mateEquiv_apply` expands its left-hand side first.
theorem mateEquiv_pullbackExteriorPowerComparison (n : ℕ) :
    mateEquiv (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction f)
        (pullbackExteriorPowerComparison f n) =
      SheafOfModules.pushforwardExteriorPowerComparison f.toRingCatSheafHom n :=
  SheafOfModules.mateEquiv_pullbackExteriorPowerComparison (pullbackPushforwardAdjunction f) n

/-- The adjunction equation characterizing the pullback comparison for modules on schemes: its
transpose is the exterior power of the unit `M ⟶ f_* f^* M` followed by the exterior-power
comparison of pushforward. -/
theorem unit_comp_pushforward_map_pullbackExteriorPowerComparison_app (n : ℕ) (M : Y.Modules) :
    (pullbackPushforwardAdjunction f).unit.app ((SheafOfModules.exteriorPower Y.sheaf n).obj M) ≫
        (pushforward f).map ((pullbackExteriorPowerComparison f n).app M) =
      (SheafOfModules.exteriorPower Y.sheaf n).map ((pullbackPushforwardAdjunction f).unit.app M) ≫
        (SheafOfModules.pushforwardExteriorPowerComparison f.toRingCatSheafHom n).app
          ((pullback f).obj M) :=
  SheafOfModules.unit_comp_pushforward_pullbackExteriorPowerComparison
    (pullbackPushforwardAdjunction f) n M

/-- In degree one, the pullback comparison for modules on schemes is the identity of `f^* M`,
read through the identifications `⋀¹ M ≅ M`. -/
theorem pullbackExteriorPowerComparison_app_comp_exteriorPowerOneIso (M : Y.Modules) :
    (pullbackExteriorPowerComparison f 1).app M ≫
        (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app ((pullback f).obj M) =
      (pullback f).map ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app M) :=
  SheafOfModules.pullbackExteriorPowerComparison_app_comp_exteriorPowerOneIso
    (pullbackPushforwardAdjunction f) M

/-- In degree zero, the pullback comparison for modules on schemes is the identification
`f^* 𝒪_Y ⟶ 𝒪_X` of `SheafOfModules.pullbackObjUnitToUnit`, read through the identifications
`⋀⁰ M ≅ 𝒪`. -/
@[reassoc]
theorem pullbackExteriorPowerComparison_app_comp_exteriorPowerZeroIso (M : Y.Modules) :
    (pullbackExteriorPowerComparison f 0).app M ≫
        (SheafOfModules.exteriorPowerZeroIso X.sheaf).hom.app ((pullback f).obj M) =
      (pullback f).map ((SheafOfModules.exteriorPowerZeroIso Y.sheaf).hom.app M) ≫
        SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom :=
  SheafOfModules.pullbackExteriorPowerComparison_app_comp_exteriorPowerZeroIso
    (pullbackPushforwardAdjunction f) M

end

end AlgebraicGeometry.Scheme.Modules
