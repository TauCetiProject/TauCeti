/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Sheafification and restriction of scalars

For a map of sheaves of rings and a locally bijective presentation of its source,
sheafifying a scalar-restricted module presheaf agrees with restricting the scalars of its
sheafification.
The comparison is the identity on the underlying additive sheaf.
-/

public section

open CategoryTheory

universe u v w t

noncomputable section

variable {C : Type w} [Category.{t} C] {J : GrothendieckTopology C}
  {A : Cᵒᵖ ⥤ RingCat.{u}} {R S : Sheaf J RingCat.{u}}
  (η : A ⟶ R.obj) (ψ : R ⟶ S) {φ : A ⟶ S.obj} (h : η ≫ ψ.hom = φ)
  [Presheaf.IsLocallyInjective J η] [Presheaf.IsLocallySurjective J η]

namespace PresheafOfModules

variable [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

local notation "F" => sheafification (𝟙 (ObjectProperty.FullSubcategory.obj S))
local notation "res" => restrictScalars φ
local notation "resSheaf" => SheafOfModules.restrictScalars ψ

-- Restrict the unit along the commutative square of ring maps.
private def restrictScalarsSheafificationUnit (P : PresheafOfModules.{v} S.obj) :
    (res).obj P ⟶ (restrictScalars η).obj ((resSheaf).obj ((F).obj P)).val :=
  homMk (CategoryTheory.toSheafify J P.presheaf) fun U r m ↦ by
    let u : P ⟶ ((F).obj P).val :=
      (sheafificationAdjunction (𝟙 S.obj)).unit.app P
    have hr : ψ.hom.app U (η.app U r) = φ.app U r :=
      congrArg (fun (g : A ⟶ S.obj) ↦ g.app U r) h
    -- The additive unit underlies u, and the two restricted actions agree by hr.
    change u.app U (φ.app U r • (show P.obj U from m)) =
      ψ.hom.app U (η.app U r) • u.app U m
    rw [hr]
    exact (u.app U).hom.map_smul _ _

private def sheafificationRestrictScalarsHom (P : PresheafOfModules.{v} S.obj) :
    (sheafification (R := R) η).obj ((res).obj P) ⟶ (resSheaf).obj ((F).obj P) :=
  (sheafificationHomEquiv (R := R) η).symm (restrictScalarsSheafificationUnit η ψ h P)

-- Scalar restriction and module sheafification use the same underlying additive sheaf.
private theorem toSheaf_map_sheafificationRestrictScalarsHom
    (P : PresheafOfModules.{v} S.obj) :
    (SheafOfModules.toSheaf R).map (sheafificationRestrictScalarsHom η ψ h P) =
      𝟙 ((SheafOfModules.toSheaf R).obj ((sheafification (R := R) η).obj ((res).obj P))) := by
  refine (toSheaf_map_sheafificationHomEquiv_symm (R := R) η _).trans ?_
  -- The restricted unit was constructed from the additive sheafification unit.
  exact (CategoryTheory.sheafificationAdjunction J AddCommGrpCat).homEquiv_symm_unit P.presheaf

/-- Sheafification commutes with restriction of scalars along a map of sheaves of rings,
using a compatible locally bijective presentation of the source. -/
def sheafificationRestrictScalarsIso (P : PresheafOfModules.{v} S.obj) :
    (sheafification (R := R) η).obj ((res).obj P) ≅ (resSheaf).obj ((F).obj P) :=
  have : IsIso (sheafificationRestrictScalarsHom η ψ h P) := by
    let G := SheafOfModules.toSheaf R
    let g := sheafificationRestrictScalarsHom η ψ h P
    have hid : IsIso (𝟙 (G.obj ((sheafification (R := R) η).obj ((res).obj P)))) := inferInstance
    have : IsIso (G.map g) := (toSheaf_map_sheafificationRestrictScalarsHom η ψ h P).symm ▸ hid
    exact isIso_of_reflects_iso g G
  asIso (sheafificationRestrictScalarsHom η ψ h P)

/-- The comparison between sheafification and scalar restriction induces the identity on
the underlying additive sheaf. -/
@[simp]
theorem toSheaf_map_sheafificationRestrictScalarsIso_hom (P : PresheafOfModules.{v} S.obj) :
    (SheafOfModules.toSheaf R).map (sheafificationRestrictScalarsIso η ψ h P).hom =
      𝟙 ((SheafOfModules.toSheaf R).obj ((sheafification (R := R) η).obj ((res).obj P))) :=
  toSheaf_map_sheafificationRestrictScalarsHom η ψ h P

/-- The scalar-restriction comparison sends the sheafification unit of a section of the
restricted presheaf to the sheafification unit of the same section of the original presheaf. -/
@[simp↓]
theorem sheafificationRestrictScalarsIso_hom_val_app_unit (P : PresheafOfModules.{v} S.obj)
    (U : Cᵒᵖ) (m : P.obj U) :
    (sheafificationRestrictScalarsIso η ψ h P).hom.val.app U
        (((sheafificationAdjunction (R := R) η).unit.app ((res).obj P)).app U m) =
      ((sheafificationAdjunction (𝟙 S.obj)).unit.app P).app U m := by
  -- Both module sheafification units are the unit of the same additive presheaf.
  exact congrArg (fun g ↦ g.hom.app U
    (((sheafificationAdjunction (𝟙 S.obj)).unit.app P).app U m))
    (toSheaf_map_sheafificationRestrictScalarsIso_hom η ψ h P)

end PresheafOfModules

end
