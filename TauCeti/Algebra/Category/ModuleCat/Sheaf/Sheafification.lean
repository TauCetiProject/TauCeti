/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Sheafification and restriction of scalars

For a map from a presheaf of commutative rings to a sheaf of commutative rings, sheafifying
a scalar-restricted module presheaf agrees with restricting the scalars of its sheafification.
The comparison is the identity on the underlying additive sheaf.
-/

public section

open CategoryTheory

universe u v w t

noncomputable section

variable {C : Type w} [Category.{t} C] {J : GrothendieckTopology C}
  {A : Cᵒᵖ ⥤ CommRingCat.{u}} (B : Sheaf J CommRingCat.{u}) (φ : A ⟶ B.obj)
  [HasWeakSheafify J CommRingCat.{u}]

local notation "Rₐ" => TauCeti.SheafOfModules.ringCatSheaf
  (Functor.obj (presheafToSheaf J CommRingCat) A)
local notation "Rᵦ" => TauCeti.SheafOfModules.ringCatSheaf B
local notation "η" => (Functor.whiskerRight (toSheafify J A) (forget₂ CommRingCat RingCat) :
  A ⋙ forget₂ CommRingCat RingCat ⟶ ObjectProperty.FullSubcategory.obj Rₐ)

namespace PresheafOfModules

variable [J.WEqualsLocallyBijective CommRingCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

local notation "F" => sheafification (𝟙 (ObjectProperty.FullSubcategory.obj Rᵦ))
local notation "res" => restrictScalars (Functor.whiskerRight φ (forget₂ CommRingCat RingCat))
local notation "resSheaf" => SheafOfModules.restrictScalars (B.sheafifyLiftToRingCat φ)

-- Restrict the unit along the commutative square of ring maps obtained by sheafifying φ.
private def restrictScalarsSheafificationUnit (P : PresheafOfModules.{v} (Rᵦ).obj) :
    (res).obj P ⟶ (restrictScalars η).obj ((resSheaf).obj ((F).obj P)).val :=
  homMk (CategoryTheory.toSheafify J P.presheaf) fun U r m ↦ by
    let u : P ⟶ ((F).obj P).val :=
      (sheafificationAdjunction (𝟙 (Rᵦ).obj)).unit.app P
    -- The additive unit underlies u. The restricted actions are along φ on the source
    -- and along the sheafification unit followed by the extended ring map on the target.
    change u.app U (φ.app U r • (show P.obj U from m)) =
      (B.sheafifyLiftToRingCat φ).hom.app U ((CategoryTheory.toSheafify J A).app U r) • u.app U m
    rw [B.sheafifyLiftToRingCat_hom_app_toSheafify_apply]
    exact (u.app U).hom.map_smul _ _

private def sheafificationRestrictScalarsHom (P : PresheafOfModules.{v} (Rᵦ).obj) :
    (sheafification (R := Rₐ) η).obj ((res).obj P) ⟶ (resSheaf).obj ((F).obj P) :=
  (sheafificationHomEquiv (R := Rₐ) η).symm (restrictScalarsSheafificationUnit B φ P)

-- Scalar restriction and module sheafification use the same underlying additive sheaf.
private theorem toSheaf_map_sheafificationRestrictScalarsHom
    (P : PresheafOfModules.{v} (Rᵦ).obj) :
    (SheafOfModules.toSheaf Rₐ).map (sheafificationRestrictScalarsHom B φ P) =
      𝟙 ((SheafOfModules.toSheaf Rₐ).obj ((sheafification (R := Rₐ) η).obj ((res).obj P))) := by
  refine (toSheaf_map_sheafificationHomEquiv_symm (R := Rₐ) η _).trans ?_
  -- The restricted unit was constructed from the additive sheafification unit.
  exact (CategoryTheory.sheafificationAdjunction J AddCommGrpCat).homEquiv_symm_unit P.presheaf

/-- Sheafification commutes with restriction of scalars along a map from a presheaf of
commutative rings to a sheaf of commutative rings. -/
def sheafificationRestrictScalarsIso (P : PresheafOfModules.{v} (Rᵦ).obj) :
    (sheafification (R := Rₐ) η).obj ((res).obj P) ≅ (resSheaf).obj ((F).obj P) :=
  have : IsIso (sheafificationRestrictScalarsHom B φ P) := by
    let G := SheafOfModules.toSheaf Rₐ
    let g := sheafificationRestrictScalarsHom B φ P
    have hid : IsIso (𝟙 (G.obj ((sheafification (R := Rₐ) η).obj ((res).obj P)))) := inferInstance
    have : IsIso (G.map g) := (toSheaf_map_sheafificationRestrictScalarsHom B φ P).symm ▸ hid
    exact isIso_of_reflects_iso g G
  asIso (sheafificationRestrictScalarsHom B φ P)

/-- The comparison between sheafification and scalar restriction induces the identity on
the underlying additive sheaf. -/
@[simp]
theorem toSheaf_map_sheafificationRestrictScalarsIso_hom (P : PresheafOfModules.{v} (Rᵦ).obj) :
    (SheafOfModules.toSheaf Rₐ).map (sheafificationRestrictScalarsIso B φ P).hom =
      𝟙 ((SheafOfModules.toSheaf Rₐ).obj ((sheafification (R := Rₐ) η).obj ((res).obj P))) :=
  toSheaf_map_sheafificationRestrictScalarsHom B φ P

/-- The scalar-restriction comparison sends the sheafification unit of a section of the
restricted presheaf to the sheafification unit of the same section of the original presheaf. -/
@[simp↓]
theorem sheafificationRestrictScalarsIso_hom_val_app_unit (P : PresheafOfModules.{v} (Rᵦ).obj)
    (U : Cᵒᵖ) (m : P.obj U) :
    (sheafificationRestrictScalarsIso B φ P).hom.val.app U
        (((sheafificationAdjunction (R := Rₐ) η).unit.app ((res).obj P)).app U m) =
      ((sheafificationAdjunction (𝟙 (Rᵦ).obj)).unit.app P).app U m := by
  -- Both module sheafification units are the unit of the same additive presheaf.
  exact congrArg (fun g ↦ g.hom.app U
    (((sheafificationAdjunction (𝟙 (Rᵦ).obj)).unit.app P).app U m))
    (toSheaf_map_sheafificationRestrictScalarsIso_hom B φ P)

end PresheafOfModules

end
