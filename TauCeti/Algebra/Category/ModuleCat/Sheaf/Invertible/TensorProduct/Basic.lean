/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-!
# Tensor products with trivial invertible sheaves

For a sheaf of commutative rings `R` on a site, the free sheaf of `R`-modules on one generator
is canonically isomorphic to the tensor unit by `SheafOfModules.freePUnitIsoUnit`, defined in
`TauCeti/Algebra/Category/ModuleCat/Sheaf/Free/Basic.lean`. This file uses that comparison to show
that tensoring an invertible sheaf with a globally trivial rank-one sheaf preserves invertibility.

## Main declarations

* `SheafOfModules.tensorProductFreePUnitIsoLeft` and
  `SheafOfModules.tensorProductFreePUnitIsoRight` identify tensoring with that standard sheaf
  with the identity. On sections they send the class of `t ⊗ s`, or of `s ⊗ t`, to `s` multiplied
  by the coordinate of `t` in the basis `SheafOfModules.freeBasis PUnit`
  (`SheafOfModules.tensorProductFreePUnitIsoLeft_hom_val_app_tmul` and
  `SheafOfModules.tensorProductFreePUnitIsoRight_hom_val_app_tmul`), so on the tensor square of
  the standard sheaf they multiply coordinates
  (`SheafOfModules.coord_tensorProductFreePUnitIsoLeft_hom_val_app_tmul` and
  `SheafOfModules.coord_tensorProductFreePUnitIsoRight_hom_val_app_tmul`);
* `SheafOfModules.IsInvertible.tensorProduct_of_iso_unit_left` and
  `SheafOfModules.IsInvertible.tensorProduct_of_iso_unit_right` show that a tensor product is
  invertible when one factor is globally trivial and the other is invertible.

These are the local computations used after refining two trivializing covers to a common cover:
both factors are the standard free rank-one sheaf there, so their tensor product is again
trivial. Restriction compatibility is provided by
`TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe u v₁ u₁

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
variable [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

namespace SheafOfModules

variable (R : Sheaf J CommRingCat.{u})

/-- Tensoring on the left by the standard free rank-one sheaf does nothing. -/
def tensorProductFreePUnitIsoLeft
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProduct R (_root_.SheafOfModules.free (R := ringCatSheaf R) PUnit) M ≅ M :=
  tensorProductCongrLeft R (freePUnitIsoUnit (ringCatSheaf R)) ≪≫
    tensorProductUnitIsoLeft R M

/-- Tensoring on the right by the standard free rank-one sheaf does nothing. -/
def tensorProductFreePUnitIsoRight
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    tensorProduct R M (_root_.SheafOfModules.free (R := ringCatSheaf R) PUnit) ≅ M :=
  tensorProductCongrRight R (freePUnitIsoUnit (ringCatSheaf R)) ≪≫
    tensorProductUnitIsoRight R M

namespace IsInvertible

variable {M N : SheafOfModules.{u} (ringCatSheaf R)}

/-- A tensor product is invertible when its left factor is isomorphic to the tensor unit and its
right factor is invertible. This is the local form used after trivializing the left factor. -/
theorem tensorProduct_of_iso_unit_left [IsInvertible N]
    (e : M ≅ _root_.SheafOfModules.unit (ringCatSheaf R)) :
    IsInvertible (tensorProduct R M N) :=
  IsInvertible.of_iso
    ((tensorProductCongrLeft R e ≪≫ tensorProductUnitIsoLeft R N).symm)

/-- A tensor product is invertible when its right factor is isomorphic to the tensor unit and its
left factor is invertible. This is the local form used after trivializing the right factor. -/
theorem tensorProduct_of_iso_unit_right [IsInvertible M]
    (e : N ≅ _root_.SheafOfModules.unit (ringCatSheaf R)) :
    IsInvertible (tensorProduct R M N) :=
  IsInvertible.of_iso
    ((tensorProductCongrRight R e ≪≫ tensorProductUnitIsoRight R M).symm)

/-- Tensoring an invertible sheaf on the left by the standard free rank-one sheaf preserves
invertibility. -/
instance tensorProduct_freePUnit_left [IsInvertible N] :
    IsInvertible
      (tensorProduct R (_root_.SheafOfModules.free (R := ringCatSheaf R) PUnit) N) :=
  tensorProduct_of_iso_unit_left R (freePUnitIsoUnit (ringCatSheaf R))

/-- Tensoring an invertible sheaf on the right by the standard free rank-one sheaf preserves
invertibility. -/
instance tensorProduct_freePUnit_right [IsInvertible M] :
    IsInvertible
      (tensorProduct R M (_root_.SheafOfModules.free (R := ringCatSheaf R) PUnit)) :=
  tensorProduct_of_iso_unit_right R (freePUnitIsoUnit (ringCatSheaf R))

end IsInvertible

end SheafOfModules

section Coordinates

open _root_.SheafOfModules (free)
open MonoidalCategory
open scoped TensorProduct

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

namespace SheafOfModules

variable (R : Sheaf J CommRingCat.{u})

/-- The isomorphism `O ⊗ M ≅ M`, for the free sheaf `O` on one generator, sends the class of a
pure tensor `t ⊗ s` of sections over `W` to `s` multiplied by the coordinate of `t` in the basis
`freeBasis PUnit W`. -/
theorem tensorProductFreePUnitIsoLeft_hom_val_app_tmul (M : SheafOfModules.{u} (ringCatSheaf R))
    (W : Cᵒᵖ) (t : (free (R := ringCatSheaf R) PUnit).val.obj W) (s : M.val.obj W) :
    (tensorProductFreePUnitIsoLeft R M).hom.val.app W
        ((tensorProductIso R _ M).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            ((free (R := ringCatSheaf R) PUnit).val ⊗ M.val)).app W
              (t ⊗ₜ[R.obj.obj W] s))) =
      (freeBasis (R := R) PUnit W).coord PUnit.unit t • s := by
  rw [tensorProductFreePUnitIsoLeft, Iso.trans_hom, _root_.SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.comp_apply, tensorProductCongrLeft_hom_val_app_tmul]
  -- The scalar of the unitor formula is the image of `t` in the sections of the unit, which
  -- `freePUnitIsoUnit_hom_val_app` identifies with the coordinate of `t`.
  exact (tensorProductUnitIsoLeft_hom_val_app_tmul R M W
    ((freePUnitIsoUnit (ringCatSheaf R)).hom.val.app W t) s).trans
    (congrArg (· • s) (freePUnitIsoUnit_hom_val_app W t))

/-- The isomorphism `M ⊗ O ≅ M`, for the free sheaf `O` on one generator, sends the class of a
pure tensor `s ⊗ t` of sections over `W` to `s` multiplied by the coordinate of `t` in the basis
`freeBasis PUnit W`. -/
theorem tensorProductFreePUnitIsoRight_hom_val_app_tmul (M : SheafOfModules.{u} (ringCatSheaf R))
    (W : Cᵒᵖ) (s : M.val.obj W) (t : (free (R := ringCatSheaf R) PUnit).val.obj W) :
    (tensorProductFreePUnitIsoRight R M).hom.val.app W
        ((tensorProductIso R M _).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (M.val ⊗ (free (R := ringCatSheaf R) PUnit).val)).app W
              (s ⊗ₜ[R.obj.obj W] t))) =
      (freeBasis (R := R) PUnit W).coord PUnit.unit t • s := by
  rw [tensorProductFreePUnitIsoRight, Iso.trans_hom, _root_.SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.comp_apply, tensorProductCongrRight_hom_val_app_tmul]
  -- The scalar of the unitor formula is the image of `t` in the sections of the unit, which
  -- `freePUnitIsoUnit_hom_val_app` identifies with the coordinate of `t`.
  exact (tensorProductUnitIsoRight_hom_val_app_tmul R M W s
    ((freePUnitIsoUnit (ringCatSheaf R)).hom.val.app W t)).trans
    (congrArg (· • s) (freePUnitIsoUnit_hom_val_app W t))

/-- On `O ⊗ O ≅ O`, for the free sheaf `O` on one generator, the tensor of two sections
multiplies their coordinates: `t ⊗ t'` goes to the section with coordinate
`coord t * coord t'`. -/
theorem coord_tensorProductFreePUnitIsoLeft_hom_val_app_tmul (W : Cᵒᵖ)
    (t t' : (free (R := ringCatSheaf R) PUnit).val.obj W) :
    (freeBasis (R := R) PUnit W).coord PUnit.unit
        ((tensorProductFreePUnitIsoLeft R (free (R := ringCatSheaf R) PUnit)).hom.val.app W
          ((tensorProductIso R _ _).inv.val.app W
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
              ((free (R := ringCatSheaf R) PUnit).val ⊗ (free (R := ringCatSheaf R) PUnit).val)).app
                W (t ⊗ₜ[R.obj.obj W] t')))) =
      (freeBasis (R := R) PUnit W).coord PUnit.unit t *
        (freeBasis (R := R) PUnit W).coord PUnit.unit t' := by
  rw [tensorProductFreePUnitIsoLeft_hom_val_app_tmul, LinearMap.map_smul, smul_eq_mul]

/-- On `O ⊗ O ≅ O`, for the free sheaf `O` on one generator, the tensor of two sections
multiplies their coordinates: `t ⊗ t'` goes to the section with coordinate
`coord t * coord t'`. -/
theorem coord_tensorProductFreePUnitIsoRight_hom_val_app_tmul (W : Cᵒᵖ)
    (t t' : (free (R := ringCatSheaf R) PUnit).val.obj W) :
    (freeBasis (R := R) PUnit W).coord PUnit.unit
        ((tensorProductFreePUnitIsoRight R (free (R := ringCatSheaf R) PUnit)).hom.val.app W
          ((tensorProductIso R _ _).inv.val.app W
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
              ((free (R := ringCatSheaf R) PUnit).val ⊗ (free (R := ringCatSheaf R) PUnit).val)).app
                W (t ⊗ₜ[R.obj.obj W] t')))) =
      (freeBasis (R := R) PUnit W).coord PUnit.unit t *
        (freeBasis (R := R) PUnit W).coord PUnit.unit t' := by
  rw [tensorProductFreePUnitIsoRight_hom_val_app_tmul, LinearMap.map_smul, smul_eq_mul, mul_comm]

end SheafOfModules

end Coordinates

end

end TauCeti
