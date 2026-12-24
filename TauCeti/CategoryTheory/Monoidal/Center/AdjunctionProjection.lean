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

The construction specializes the native tensor identity to the rigid centre.
It needs no field, semisimplicity or simple-unit hypothesis.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.OplaxMonoidal
universe v u
namespace CategoryTheory.Center
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {R : C ⥤ Center C} (adj : Center.forget C ⊣ R)

private theorem tensorIdentity_hom_app_eq_homEquiv
    {C₁ D₁ : Type*} [Category* C₁] [Category* D₁]
    [MonoidalCategory C₁] [MonoidalCategory D₁]
    {F : C₁ ⥤ D₁} {G : D₁ ⥤ C₁} [F.Monoidal] (a : F ⊣ G)
    (X Y : C₁) [ExactPairing X Y] (T : D₁) :
    (a.tensorIdentity X Y).hom.app T =
      a.homEquiv _ _ (δ F X (G.obj T) ≫ F.obj X ◁ a.counit.app T) := by
  change (a.tensorIdentity X Y).hom.app T =
    a.homEquiv (X ⊗ G.obj T) (F.obj X ⊗ T)
      (δ F X (G.obj T) ≫ F.obj X ◁ a.counit.app T)
  apply (a.homEquiv (X ⊗ G.obj T) (F.obj X ⊗ T)).symm.injective
  rw [Equiv.symm_apply_apply]
  exact a.homEquiv_symm_tensorIdentity_hom_app X Y T

private theorem tensorIdentity_hom_app
    {C₁ D₁ : Type*} [Category* C₁] [Category* D₁]
    [MonoidalCategory C₁] [MonoidalCategory D₁]
    {F : C₁ ⥤ D₁} {G : D₁ ⥤ C₁} [F.Monoidal] (a : F ⊣ G)
    (X Y : C₁) [ExactPairing X Y] (T : D₁) :
    let := a.rightAdjointLaxMonoidal
    (a.tensorIdentity X Y).hom.app T =
      a.unit.app X ▷ G.obj T ≫ Functor.LaxMonoidal.μ G (F.obj X) T := by
  let := a.rightAdjointLaxMonoidal
  dsimp only
  rw [tensorIdentity_hom_app_eq_homEquiv, Adjunction.rightAdjointLaxMonoidal_μ]
  simp only [Functor.id_obj]
  let η : X ⟶ G.obj (F.obj X) := a.unit.app X
  change a.homEquiv _ _ _ = η ▷ G.obj T ≫ a.homEquiv _ _ _
  rw [← a.homEquiv_naturality_left (η ▷ G.obj T)]
  congr 1
  simp only [map_whiskerRight, Category.assoc, μ_δ_assoc, tensorHom_def, η]
  rw [← comp_whiskerRight_assoc, a.left_triangle_components X]
  simp only [id_whiskerRight, Category.id_comp]

private theorem tensorIdentity_naturality_left
    {C₁ D₁ : Type*} [Category* C₁] [Category* D₁]
    [MonoidalCategory C₁] [MonoidalCategory D₁]
    {F : C₁ ⥤ D₁} {G : D₁ ⥤ C₁} [F.Monoidal] (a : F ⊣ G)
    (X Y : C₁) [ExactPairing X Y] {X' Y' : C₁} [ExactPairing X' Y']
    (f : X ⟶ X') (T : D₁) :
    f ▷ G.obj T ≫ (a.tensorIdentity X' Y').hom.app T =
      (a.tensorIdentity X Y).hom.app T ≫ G.map (F.map f ▷ T) := by
  let := a.rightAdjointLaxMonoidal
  rw [tensorIdentity_hom_app, tensorIdentity_hom_app]
  have h : f ≫ a.unit.app X' = a.unit.app X ≫ G.map (F.map f) := by
    simpa only [Functor.id_map, Functor.comp_map] using a.unit.naturality f
  rw [← Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left]
  exact (Category.assoc _ _ _).symm

/-- The projection formula `Z ⊗ R(X) ≅ R(Z.1 ⊗ X)`, natural in `X`. -/
def rightAdjointProjectionIso (Z : Center C) :
    R ⋙ tensorLeft Z ≅ tensorLeft ((Center.forget C).obj Z) ⋙ R :=
  adj.tensorIdentity Z Zᘁ

/-- The forward component at `X` is the adjoint transpose of
`Functor.OplaxMonoidal.δ ≫ Z.1 ◁ adj.counit.app X`. -/
theorem rightAdjointProjectionIso_hom_app_eq_homEquiv (Z : Center C) (X : C) :
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.homEquiv _ _
        (Functor.OplaxMonoidal.δ (Center.forget C) Z (R.obj X) ≫
          Z.1 ◁ adj.counit.app X) := by
  exact tensorIdentity_hom_app_eq_homEquiv adj Z Zᘁ X

/-- The projection is the actual lax comparison precomposed with the adjunction unit. -/
theorem rightAdjointProjectionIso_hom_app (Z : Center C) (X : C) :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.unit.app Z ▷ R.obj X ≫ Functor.LaxMonoidal.μ R Z.1 X := by
  exact tensorIdentity_hom_app adj Z Zᘁ X

/-- The tensor unit specializes the projection formula to the underlying adjunction monad. -/
def rightAdjointTensorUnitIso (Z : Center C) :
    Z ⊗ R.obj (𝟙_ C) ≅ R.obj Z.1 :=
  (rightAdjointProjectionIso adj Z).app (𝟙_ C) ≪≫ R.mapIso (ρ_ Z.1)

/-- The monad comparison uses the original lax product and the right unitor. -/
theorem rightAdjointTensorUnitIso_hom (Z : Center C) :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointTensorUnitIso adj Z).hom =
      adj.unit.app Z ▷ R.obj (𝟙_ C) ≫
        Functor.LaxMonoidal.μ R Z.1 (𝟙_ C) ≫ R.map (ρ_ Z.1).hom := by
  let := adj.rightAdjointLaxMonoidal
  dsimp only
  rw [rightAdjointTensorUnitIso, Iso.trans_hom, Iso.app_hom,
    rightAdjointProjectionIso_hom_app]
  change (_ ≫ _) ≫ R.map (ρ_ Z.1).hom = _ ≫ _ ≫ R.map (ρ_ Z.1).hom
  exact Category.assoc _ _ _

/-- The projection comparison is natural in the central object. -/
@[reassoc]
theorem rightAdjointProjectionIso_naturality_left {Z Z' : Center C}
    (f : Z ⟶ Z') (X : C) :
    f ▷ R.obj X ≫ (rightAdjointProjectionIso adj Z').hom.app X =
      (rightAdjointProjectionIso adj Z).hom.app X ≫ R.map (f.f ▷ X) := by
  exact tensorIdentity_naturality_left adj Z Zᘁ f X

/-- The natural isomorphism `tensorRight (R(𝟙)) ≅ Center.forget C ⋙ R`. -/
def rightAdjointTensorUnitNatIso :
    tensorRight (R.obj (𝟙_ C)) ≅ Center.forget C ⋙ R :=
  NatIso.ofComponents (rightAdjointTensorUnitIso adj) fun {Z Z'} f ↦ by
    dsimp only [tensorRight]
    rw [rightAdjointTensorUnitIso_hom, rightAdjointTensorUnitIso_hom]
    erw [← Category.assoc (adj.unit.app Z' ▷ _) _ _,
      ← Category.assoc (adj.unit.app Z ▷ _) _ _,
      ← rightAdjointProjectionIso_hom_app, ← rightAdjointProjectionIso_hom_app]
    simp only [Functor.comp_map, Center.forget_map]
    erw [← Category.assoc, rightAdjointProjectionIso_naturality_left,
      Category.assoc, ← R.map_comp, rightUnitor_naturality, R.map_comp]
    exact (Category.assoc _ _ _).symm

/-- The forward component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointTensorUnitNatIso_hom_app (Z : Center C) :
    (rightAdjointTensorUnitNatIso adj).hom.app Z = (rightAdjointTensorUnitIso adj Z).hom :=
  by
    change (rightAdjointTensorUnitIso adj Z).hom = _
    rfl

/-- The inverse component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointTensorUnitNatIso_inv_app (Z : Center C) :
    (rightAdjointTensorUnitNatIso adj).inv.app Z = (rightAdjointTensorUnitIso adj Z).inv :=
  by
    change (rightAdjointTensorUnitIso adj Z).inv = _
    rfl

end CategoryTheory.Center
