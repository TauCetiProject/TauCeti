/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Rigid
public import TauCeti.CategoryTheory.Monoidal.AdjunctionRetraction
public import TauCeti.CategoryTheory.Monoidal.Rigid.ProjectionFormula

/-!
# Projection formula for a right adjoint to the centre forgetful functor

For a central object `Z` with a right dual, an adjunction `Center.forget C ⊣ R` gives the
natural isomorphism `Z ⊗ R(X) ≅ R(Z.1 ⊗ X)`. Its forward map is the adjunction unit
whiskered with `R(X)`, followed by the canonical lax monoidal product. At the tensor unit this
identifies `Z ⊗ R(𝟙_ C)` with `R(Z.1)`. When the centre is right rigid, these tensor-unit
isomorphisms are the components of a natural isomorphism in `Z`.

The construction specializes `CategoryTheory.Adjunction.tensorIdentityIso` to the centre.
It needs no field, semisimplicity or simple-unit hypothesis.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.OplaxMonoidal
universe v u
namespace CategoryTheory.Center
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {R : C ⥤ Center C} (adj : Center.forget C ⊣ R)

section Pointwise

variable (Z : Center C) [HasRightDual Z]

/-- The projection formula `Z ⊗ R(X) ≅ R(Z.1 ⊗ X)`, natural in `X`. -/
def rightAdjointProjectionIso :
    R ⋙ tensorLeft Z ≅ tensorLeft ((Center.forget C).obj Z) ⋙ R :=
  adj.tensorIdentityIso Z Zᘁ

/-- The forward component at `X` is the adjoint transpose of
`Functor.OplaxMonoidal.δ ≫ Z.1 ◁ adj.counit.app X`. -/
theorem rightAdjointProjectionIso_hom_app_eq_homEquiv (X : C) :
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.homEquiv _ _
        (Functor.OplaxMonoidal.δ (Center.forget C) Z (R.obj X) ≫
          Z.1 ◁ adj.counit.app X) := by
  exact adj.tensorIdentityIso_hom_app_eq_homEquiv Z Zᘁ X

/-- The forward component at `X` is the adjunction unit whiskered with `R(X)`, followed by the lax
monoidal product of `R`. -/
theorem rightAdjointProjectionIso_hom_app (X : C) :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.unit.app Z ▷ R.obj X ≫ Functor.LaxMonoidal.μ R Z.1 X := by
  let := adj.rightAdjointLaxMonoidal
  exact adj.tensorIdentityIso_hom_app Z Zᘁ X

/-- The isomorphism `Z ⊗ R(𝟙) ≅ R(Z.1)`: the projection formula at the tensor unit, followed
by the right unitor. The target is the value at `Z` of the monad `Center.forget C ⋙ R`. -/
def rightAdjointTensorUnitIso :
    Z ⊗ R.obj (𝟙_ C) ≅ R.obj Z.1 :=
  adj.tensorUnitComparisonIso Z Zᘁ

/-- The forward map is the adjunction unit whiskered with `R(𝟙)`, followed by the lax monoidal
product of `R` and `R` applied to the right unitor. -/
theorem rightAdjointTensorUnitIso_hom :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointTensorUnitIso adj Z).hom = adj.tensorUnitComparison Z := by
  let := adj.rightAdjointLaxMonoidal
  exact adj.tensorUnitComparisonIso_hom Z Zᘁ

end Pointwise

/-- The projection comparison is natural in the central object. -/
@[reassoc]
theorem rightAdjointProjectionIso_naturality_left {Z Z' : Center C}
    [HasRightDual Z] [HasRightDual Z']
    (f : Z ⟶ Z') (X : C) :
    f ▷ R.obj X ≫ (rightAdjointProjectionIso adj Z').hom.app X =
      (rightAdjointProjectionIso adj Z).hom.app X ≫ R.map (f.f ▷ X) :=
  adj.tensorIdentityIso_naturality_left f X

variable [RightRigidCategory (Center C)]

/-- The natural isomorphism `tensorRight (R(𝟙)) ≅ Center.forget C ⋙ R`. -/
def rightAdjointTensorUnitNatIso :
    tensorRight (R.obj (𝟙_ C)) ≅ Center.forget C ⋙ R := by
  let := adj.rightAdjointLaxMonoidal
  letI : ∀ Z : Center C, IsIso (adj.tensorUnitComparison Z) := fun Z ↦ by
    rw [← adj.tensorUnitComparisonIso_hom Z Zᘁ]
    infer_instance
  exact adj.tensorUnitComparisonNatIso

/-- The forward component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointTensorUnitNatIso_hom_app (Z : Center C) :
    (rightAdjointTensorUnitNatIso adj).hom.app Z = (rightAdjointTensorUnitIso adj Z).hom :=
  by
    let := adj.rightAdjointLaxMonoidal
    unfold rightAdjointTensorUnitNatIso
    rw [Adjunction.tensorUnitComparisonNatIso_hom_app, rightAdjointTensorUnitIso_hom]

/-- The inverse component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointTensorUnitNatIso_inv_app (Z : Center C) :
    (rightAdjointTensorUnitNatIso adj).inv.app Z = (rightAdjointTensorUnitIso adj Z).inv :=
  by
    have h : (rightAdjointTensorUnitNatIso adj).app Z = rightAdjointTensorUnitIso adj Z := by
      apply Iso.ext
      exact rightAdjointTensorUnitNatIso_hom_app adj Z
    exact congrArg Iso.inv h

end CategoryTheory.Center
