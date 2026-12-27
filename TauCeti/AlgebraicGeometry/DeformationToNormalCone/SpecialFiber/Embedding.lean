/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DeformationToNormalCone.SpecialFiber

/-!
# The normal cone as a closed subscheme of the deformation space

Let `i : X ⟶ Y` be a closed immersion. The morphism from the normal cone `C_X Y` to the deformation
space of the ideal sheaf of `i` is a closed immersion over `C_X Y ⟶ X ⟶ Y`, and the parameter of the
deformation space vanishes on `C_X Y`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_normalConeToDeformationSpace`: the morphism from
  the normal cone to the deformation space is a closed immersion.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]

/-- The embedding of the normal cone in the deformation space lies over `C_X Y ⟶ X ⟶ Y`. -/
@[reassoc (attr := simp)]
lemma normalConeToDeformationSpace_toBase :
    i.normalConeToDeformationSpace ≫ i.ker.deformationSpaceToBase = i.normalConeToBase ≫ i := by
  rw [← deformationSpaceToAffineLine_over, i.isPullback_normalConeToDeformationSpace.w_assoc,
    AffineSpace.homOfVector_over, Category.comp_id]

/-- The parameter of the deformation space vanishes on the normal cone. -/
@[simp]
lemma normalConeToDeformationSpace_appTop_parameter :
    i.normalConeToDeformationSpace.appTop i.ker.deformationSpaceParameter = 0 := by
  rw [← i.ker.deformationSpaceToAffineLine_appTop_coord (ULift.up ()),
    ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
    i.isPullback_normalConeToDeformationSpace.w, Scheme.Hom.comp_appTop,
    ConcreteCategory.comp_apply, AffineSpace.homOfVector_appTop_coord, map_zero]

/-- The normal cone is a closed subscheme of the deformation space. -/
instance isClosedImmersion_normalConeToDeformationSpace :
    IsClosedImmersion i.normalConeToDeformationSpace := by
  -- The zero section of the affine line is a section of a separated morphism.
  let z : Y ⟶ 𝔸(ULift.{u} Unit; Y) := AffineSpace.homOfVector (𝟙 Y) fun _ ↦ 0
  have h : IsClosedImmersion (z ≫ 𝔸(ULift.{u} Unit; Y) ↘ Y) := by
    rw [AffineSpace.homOfVector_over]
    infer_instance
  have hz : IsClosedImmersion z := .of_comp _ (𝔸(ULift.{u} Unit; Y) ↘ Y)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    i.isPullback_normalConeToDeformationSpace.flip hz

end AlgebraicGeometry.Scheme.Hom
