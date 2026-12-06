/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Pullback comparison for symmetric powers of modules on schemes

For a morphism of schemes `f : X ⟶ Y`, this file specializes the sheaf-theoretic comparison to
the canonical natural map `f^* (Symⁿ M) ⟶ Symⁿ (f^* M)`. Its transpose is characterized by the
pullback--pushforward adjunction equation. It is an isomorphism at every module in every degree,
quasi-coherent or not, by the stalkwise computation on ringed spaces
(`SheafOfModules.isIso_pullbackSymmetricPowerComparison`). In degree one it is the identity under
the degree-one identifications, and in degree zero it is the identification `f^* 𝒪_Y ≅ 𝒪_X` of
`SheafOfModules.pullbackObjUnitToUnit`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pullbackSymmetricPowerComparison`: the canonical comparison
  between pullback and symmetric power;
* `AlgebraicGeometry.Scheme.Modules.isIso_pullbackSymmetricPowerComparison`: it is a natural
  isomorphism.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.16.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The canonical comparison `f^* (Symⁿ M) ⟶ Symⁿ (f^* M)` for modules on schemes, obtained
from the sheaf comparison along `f.toRingCatSheafHom`. -/
def pullbackSymmetricPowerComparison (n : ℕ) :
    SheafOfModules.symmetricPower Y.sheaf n ⋙ pullback f ⟶
      pullback f ⋙ SheafOfModules.symmetricPower X.sheaf n :=
  SheafOfModules.pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction f) n

/-- The scheme comparison is the sheaf comparison for the scheme pullback adjunction. -/
theorem pullbackSymmetricPowerComparison_eq (n : ℕ) :
    pullbackSymmetricPowerComparison f n =
      SheafOfModules.pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction f) n :=
  (rfl)

/-- The canonical symmetric-power pullback comparison for modules on schemes is a natural
isomorphism in every degree. -/
instance isIso_pullbackSymmetricPowerComparison (n : ℕ) :
    IsIso (pullbackSymmetricPowerComparison f n) := by
  rw [pullbackSymmetricPowerComparison_eq]
  exact SheafOfModules.isIso_pullbackSymmetricPowerComparison f.toRingCatSheafHom n

/-- The component of the canonical symmetric-power comparison at any scheme module is an
isomorphism. -/
instance isIso_pullbackSymmetricPowerComparison_app (n : ℕ) (M : Y.Modules) :
    IsIso ((pullbackSymmetricPowerComparison f n).app M) :=
  NatIso.isIso_app_of_isIso (pullbackSymmetricPowerComparison f n) M

/-- The mate of the scheme comparison under the pullback--pushforward adjunction is the
pushforward comparison along `f.toRingCatSheafHom`. -/
-- Not a simp lemma: `mateEquiv_apply` expands its left-hand side first.
theorem mateEquiv_pullbackSymmetricPowerComparison (n : ℕ) :
    mateEquiv (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction f)
        (pullbackSymmetricPowerComparison f n) =
      SheafOfModules.pushforwardSymmetricPowerComparison f.toRingCatSheafHom n :=
  SheafOfModules.mateEquiv_pullbackSymmetricPowerComparison (pullbackPushforwardAdjunction f) n

/-- The adjunction equation characterizing the pullback comparison for modules on schemes. -/
theorem unit_comp_pushforward_map_pullbackSymmetricPowerComparison_app
    (n : ℕ) (M : Y.Modules) :
    (pullbackPushforwardAdjunction f).unit.app
        ((SheafOfModules.symmetricPower Y.sheaf n).obj M) ≫
      (pushforward f).map ((pullbackSymmetricPowerComparison f n).app M) =
    (SheafOfModules.symmetricPower Y.sheaf n).map
        ((pullbackPushforwardAdjunction f).unit.app M) ≫
      (SheafOfModules.pushforwardSymmetricPowerComparison f.toRingCatSheafHom n).app
        ((pullback f).obj M) :=
  SheafOfModules.unit_comp_pushforward_pullbackSymmetricPowerComparison
    (pullbackPushforwardAdjunction f) n M

/-- In degree one, the pullback comparison is the identity of `f^* M`, read through the
identifications `Sym¹ M ≅ M`. -/
theorem pullbackSymmetricPowerComparison_app_comp_symmetricPowerOneIso (M : Y.Modules) :
    (pullbackSymmetricPowerComparison f 1).app M ≫
        (SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app ((pullback f).obj M) =
      (pullback f).map ((SheafOfModules.symmetricPowerOneIso Y.sheaf).hom.app M) :=
  SheafOfModules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerOneIso
    (pullbackPushforwardAdjunction f) M

/-- In degree zero, the pullback comparison for modules on schemes is the identification
`f^* 𝒪_Y ⟶ 𝒪_X` of `SheafOfModules.pullbackObjUnitToUnit`, read through the identifications
`Sym⁰ M ≅ 𝒪`. -/
@[reassoc]
theorem pullbackSymmetricPowerComparison_app_comp_symmetricPowerZeroIso (M : Y.Modules) :
    (pullbackSymmetricPowerComparison f 0).app M ≫
        (SheafOfModules.symmetricPowerZeroIso X.sheaf).hom.app ((pullback f).obj M) =
      (pullback f).map ((SheafOfModules.symmetricPowerZeroIso Y.sheaf).hom.app M) ≫
        SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom :=
  SheafOfModules.pullbackSymmetricPowerComparison_app_comp_symmetricPowerZeroIso
    (pullbackPushforwardAdjunction f) M

end

end AlgebraicGeometry.Scheme.Modules
