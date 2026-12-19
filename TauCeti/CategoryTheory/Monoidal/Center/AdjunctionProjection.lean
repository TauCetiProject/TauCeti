/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.ProjectionFormula

/-!
# Projection formula for a right adjoint to the centre forgetful functor

In a rigid monoidal category, any adjunction `Center.forget C ⊣ R` gives the
natural isomorphism `Z ⊗ R(X) ≅ R(Z.1 ⊗ X)`. Its forward map is the adjunction
unit whiskered with `R(X)`, followed by the canonical lax monoidal product.
At the tensor unit this identifies `Z ⊗ R(𝟙_ C)` with `R(Z.1)`.

The construction uses the native rigid centre, tensor adjunctions and uniqueness
of right adjoints. It needs no field, semisimplicity or simple-unit hypothesis.
The tensor-unit specialization identifies tensoring with `R(𝟙)` with the
underlying functor of the adjunction monad.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory
universe v u
namespace CategoryTheory.Center
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {R : C ⥤ Center C} (adj : Center.forget C ⊣ R)

/-- The projection formula `Z ⊗ R(X) ≅ R(Z.1 ⊗ X)`, natural in `X`. -/
def rightAdjointProjectionIso (Z : Center C) :
    R ⋙ tensorLeft Z ≅
      tensorLeft ((Center.forget C).obj Z) ⋙ R :=
  adj.projectionIso Z Zᘁ

/-- The forward component at `X` is the adjoint transpose of
`δ ≫ Z.1 ◁ adj.counit.app X`. -/
theorem rightAdjointProjectionIso_hom_app_eq_homEquiv (Z : Center C) (X : C) :
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.homEquiv _ _
        (Functor.OplaxMonoidal.δ (Center.forget C) Z (R.obj X) ≫
          Z.1 ◁ adj.counit.app X) := by
  exact adj.projectionIso_hom_app_eq_homEquiv Z Zᘁ X

/-- The projection is the actual lax comparison precomposed with the adjunction unit. -/
theorem rightAdjointProjectionIso_hom_app (Z : Center C) (X : C) :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.unit.app Z ▷ R.obj X ≫
        Functor.LaxMonoidal.μ R Z.1 X := by
  exact adj.projectionIso_hom_app Z Zᘁ X

/-- The tensor unit specializes the projection formula to the underlying adjunction monad. -/
def rightAdjointTensorUnitIso (Z : Center C) :
    Z ⊗ R.obj (𝟙_ C) ≅
      R.obj Z.1 :=
  adj.projectionTensorUnitIso Z Zᘁ

/-- The monad comparison uses the original lax product and the right unitor. -/
theorem rightAdjointTensorUnitIso_hom (Z : Center C) :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointTensorUnitIso adj Z).hom =
      adj.unit.app Z ▷
          R.obj (𝟙_ C) ≫
        Functor.LaxMonoidal.μ R Z.1 (𝟙_ C) ≫
          R.map (ρ_ Z.1).hom := by
  let := adj.rightAdjointLaxMonoidal
  dsimp only
  rw [rightAdjointTensorUnitIso, Adjunction.projectionTensorUnitIso_hom]
  -- The forgetful object is definitionally the underlying central object.
  erw [← rightAdjointProjectionIso_hom_app_eq_homEquiv, rightAdjointProjectionIso_hom_app]
  exact Category.assoc _ _ _

/-- The projection comparison is natural in the central object. -/
@[reassoc]
theorem rightAdjointProjectionIso_naturality_left {Z Z' : Center C}
    (f : Z ⟶ Z') (X : C) :
    f ▷ R.obj X ≫ (rightAdjointProjectionIso adj Z').hom.app X =
      (rightAdjointProjectionIso adj Z).hom.app X ≫ R.map (f.f ▷ X) := by
  exact adj.projectionIso_naturality_left Z Zᘁ (Y' := Z'ᘁ) f X

/-- The natural isomorphism `tensorRight (R(𝟙)) ≅ Center.forget C ⋙ R`,
whose components `rightAdjointTensorUnitIso` identify `Z ⊗ R(𝟙) ≅ R(Z.1)`. -/
def rightAdjointTensorUnitNatIso :
    tensorRight (R.obj (𝟙_ C)) ≅ Center.forget C ⋙ R :=
  NatIso.ofComponents (rightAdjointTensorUnitIso adj) fun {Z Z'} f ↦ by
    dsimp only [tensorRight]
    rw [rightAdjointTensorUnitIso_hom, rightAdjointTensorUnitIso_hom]
    -- Reassociate the public component formulas across the forgetful-object wrapper.
    erw [← Category.assoc (adj.unit.app Z' ▷ _) _ _,
      ← Category.assoc (adj.unit.app Z ▷ _) _ _,
      ← rightAdjointProjectionIso_hom_app, ← rightAdjointProjectionIso_hom_app]
    simp only [Functor.comp_map, Center.forget_map]
    -- `erw` identifies the forgetful object with the underlying central object.
    erw [← Category.assoc, rightAdjointProjectionIso_naturality_left,
      Category.assoc, ← R.map_comp, rightUnitor_naturality, R.map_comp]
    exact (Category.assoc _ _ _).symm

/-- The forward component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointTensorUnitNatIso_hom_app (Z : Center C) :
    (rightAdjointTensorUnitNatIso adj).hom.app Z = (rightAdjointTensorUnitIso adj Z).hom :=
  (rfl)

/-- The inverse component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointTensorUnitNatIso_inv_app (Z : Center C) :
    (rightAdjointTensorUnitNatIso adj).inv.app Z = (rightAdjointTensorUnitIso adj Z).inv :=
  (rfl)

end CategoryTheory.Center
