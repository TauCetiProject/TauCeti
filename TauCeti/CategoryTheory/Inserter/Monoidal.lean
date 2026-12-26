/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The monoidal structure on an inserter

Let `F G : C ⥤ D` be functors between monoidal categories, with `F` oplax monoidal and `G` lax
monoidal. The inserter of `F` and `G`, whose objects are the pairs of an object `X` of `C` and a
morphism `x : F X ⟶ G X`, is then a monoidal category. The tensor product of `(X, x)` and `(Y, y)`
is `X ⊗ Y` with the structure morphism
`F (X ⊗ Y) ⟶ F X ⊗ F Y ⟶ G X ⊗ G Y ⟶ G (X ⊗ Y)`.

## Main definitions

* `CategoryTheory.Inserter.monoidalCategory`: the monoidal structure on `Inserter F G`, for `F`
  oplax monoidal and `G` lax monoidal.
* `CategoryTheory.Inserter.projMonoidal`: the projection `Inserter F G ⥤ C` is monoidal.
* `CategoryTheory.Inserter.symmetricCategory`: the inserter is symmetric monoidal, for `F` braided,
  `G` lax braided, and `C` and `D` symmetric.

## Main results

* `CategoryTheory.Inserter.isMonoidal_isIso_hom`: for `F` and `G` monoidal, the objects with
  invertible structure morphism are closed under tensor products and contain the unit.

## References

* [nLab, *inserter*](https://ncatlab.org/nlab/show/inserter)
* The construction follows the monoidal structure of `TauCeti.FrobeniusModuleCat`.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Inserter

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section Monoidal

variable {F G : C ⥤ D} [F.OplaxMonoidal] [G.LaxMonoidal]

private theorem tensorHom_comm {x₁ y₁ x₂ y₂ : Inserter F G} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    F.map (f.hom ⊗ₘ g.hom) ≫ δ F y₁.obj y₂.obj ≫ (y₁.hom ⊗ₘ y₂.hom) ≫ μ G y₁.obj y₂.obj =
      (δ F x₁.obj x₂.obj ≫ (x₁.hom ⊗ₘ x₂.hom) ≫ μ G x₁.obj x₂.obj) ≫
        G.map (f.hom ⊗ₘ g.hom) := by
  simp only [Category.assoc, ← δ_natural_assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, comm]

private theorem associator_comm (x y z : Inserter F G) :
    F.map (α_ x.obj y.obj z.obj).hom ≫ δ F x.obj (y.obj ⊗ z.obj) ≫
        (x.hom ⊗ₘ (δ F y.obj z.obj ≫ (y.hom ⊗ₘ z.hom) ≫ μ G y.obj z.obj)) ≫
          μ G x.obj (y.obj ⊗ z.obj) =
      (δ F (x.obj ⊗ y.obj) z.obj ≫
        ((δ F x.obj y.obj ≫ (x.hom ⊗ₘ y.hom) ≫ μ G x.obj y.obj) ⊗ₘ z.hom) ≫
          μ G (x.obj ⊗ y.obj) z.obj) ≫ G.map (α_ x.obj y.obj z.obj).hom := by
  have hr : x.hom ⊗ₘ (δ F y.obj z.obj ≫ (y.hom ⊗ₘ z.hom) ≫ μ G y.obj z.obj) =
      F.obj x.obj ◁ δ F y.obj z.obj ≫ (x.hom ⊗ₘ y.hom ⊗ₘ z.hom) ≫
        G.obj x.obj ◁ μ G y.obj z.obj := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have hl : (δ F x.obj y.obj ≫ (x.hom ⊗ₘ y.hom) ≫ μ G x.obj y.obj) ⊗ₘ z.hom =
      δ F x.obj y.obj ▷ F.obj z.obj ≫ ((x.hom ⊗ₘ y.hom) ⊗ₘ z.hom) ≫
        μ G x.obj y.obj ▷ G.obj z.obj := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  simp only [hr, hl, Category.assoc, Functor.LaxMonoidal.associativity]
  rw [← Functor.OplaxMonoidal.associativity_assoc, associator_naturality_assoc]

private theorem leftUnitor_comm (x : Inserter F G) :
    F.map (λ_ x.obj).hom ≫ x.hom =
      (δ F (𝟙_ C) x.obj ≫ ((η F ≫ ε G) ⊗ₘ x.hom) ≫ μ G (𝟙_ C) x.obj) ≫
        G.map (λ_ x.obj).hom := by
  have h : (η F ≫ ε G) ⊗ₘ x.hom = η F ▷ F.obj x.obj ≫ 𝟙_ D ◁ x.hom ≫ ε G ▷ G.obj x.obj := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  simp only [h, Category.assoc, ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]
  simp

private theorem rightUnitor_comm (x : Inserter F G) :
    F.map (ρ_ x.obj).hom ≫ x.hom =
      (δ F x.obj (𝟙_ C) ≫ (x.hom ⊗ₘ (η F ≫ ε G)) ≫ μ G x.obj (𝟙_ C)) ≫
        G.map (ρ_ x.obj).hom := by
  have h : x.hom ⊗ₘ (η F ≫ ε G) = F.obj x.obj ◁ η F ≫ x.hom ▷ 𝟙_ D ≫ G.obj x.obj ◁ ε G := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  simp only [h, Category.assoc, ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality]
  simp

/-- The tensor product, the unit and the structure isomorphisms of an inserter, over those of the
source category. -/
@[simps]
instance monoidalCategoryStruct : MonoidalCategoryStruct (Inserter F G) where
  tensorObj x y :=
    { obj := x.obj ⊗ y.obj
      hom := δ F x.obj y.obj ≫ (x.hom ⊗ₘ y.hom) ≫ μ G x.obj y.obj }
  tensorUnit :=
    { obj := 𝟙_ C
      hom := η F ≫ ε G }
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, by exact tensorHom_comm f g⟩
  whiskerLeft x _ _ f := ⟨x.obj ◁ f.hom, by simpa using tensorHom_comm (𝟙 x) f⟩
  whiskerRight f y := ⟨f.hom ▷ y.obj, by simpa using tensorHom_comm f (𝟙 y)⟩
  associator x y z := mkIso (α_ x.obj y.obj z.obj) (by exact associator_comm x y z)
  leftUnitor x := mkIso (λ_ x.obj) (by exact leftUnitor_comm x)
  rightUnitor x := mkIso (ρ_ x.obj) (by exact rightUnitor_comm x)

variable (F G) in
/-- The data that induces the monoidal structure on an inserter from its projection, which preserves
the tensor product and the unit strictly. -/
def projInducingFunctorData : Monoidal.InducingFunctorData (proj F G) where
  μIso _ _ := .refl _
  εIso := .refl _

/-- The monoidal structure on the inserter of an oplax monoidal functor `F` and a lax monoidal
functor `G`. The structure morphism of `x ⊗ y` is
`F (X ⊗ Y) ⟶ F X ⊗ F Y ⟶ G X ⊗ G Y ⟶ G (X ⊗ Y)`. -/
instance monoidalCategory : MonoidalCategory (Inserter F G) :=
  Monoidal.induced (proj F G) (projInducingFunctorData F G)

/-- The projection of an inserter to the source category is a monoidal functor. -/
instance projMonoidal : (proj F G).Monoidal :=
  Monoidal.fromInducedMonoidal (proj F G) (projInducingFunctorData F G)

@[simp] theorem proj_ε : ε (proj F G) = 𝟙 (𝟙_ C) := (rfl)

@[simp] theorem proj_η : η (proj F G) = 𝟙 (𝟙_ C) := (rfl)

@[simp] theorem proj_μ (x y : Inserter F G) : μ (proj F G) x y = 𝟙 (x.obj ⊗ y.obj) := (rfl)

@[simp] theorem proj_δ (x y : Inserter F G) : δ (proj F G) x y = 𝟙 (x.obj ⊗ y.obj) := (rfl)

end Monoidal

section Braided

variable [BraidedCategory C] [BraidedCategory D] {F G : C ⥤ D} [F.Braided] [G.LaxBraided]

private theorem braiding_comm (x y : Inserter F G) :
    F.map (β_ x.obj y.obj).hom ≫ (y ⊗ x).hom = (x ⊗ y).hom ≫ G.map (β_ x.obj y.obj).hom := by
  simp only [monoidalCategoryStruct_tensorObj_hom, Category.assoc]
  rw [Functor.map_braiding, Functor.LaxBraided.braided]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [BraidedCategory.braiding_naturality_assoc]

/-- The braiding on the inserter of a braided functor and a lax braided functor. -/
instance braidedCategory : BraidedCategory (Inserter F G) :=
  .ofFaithful (proj F G) fun x y ↦ mkIso (β_ x.obj y.obj) (by exact braiding_comm x y)

@[simp] theorem braiding_hom_hom (x y : Inserter F G) :
    (β_ x y).hom.hom = (β_ x.obj y.obj).hom := (rfl)

@[simp] theorem braiding_inv_hom (x y : Inserter F G) :
    (β_ x y).inv.hom = (β_ x.obj y.obj).inv := (rfl)

/-- The projection of an inserter to the source category is a braided functor. -/
instance projBraided : (proj F G).Braided where

end Braided

/-- The inserter of a braided functor and a lax braided functor between symmetric monoidal
categories is symmetric monoidal. -/
instance symmetricCategory [SymmetricCategory C] [SymmetricCategory D] {F G : C ⥤ D}
    [F.Braided] [G.LaxBraided] : SymmetricCategory (Inserter F G) :=
  .ofFaithful (proj F G)

/-- For monoidal functors `F` and `G`, the objects of the inserter whose structure morphism
`F X ⟶ G X` is invertible contain the unit and are closed under tensor products. -/
instance isMonoidal_isIso_hom {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] :
    ObjectProperty.IsMonoidal (fun x : Inserter F G ↦ IsIso x.hom) where
  prop_unit := by
    rw [monoidalCategoryStruct_tensorUnit_hom]
    infer_instance
  prop_tensor x y hx hy := by
    have : IsIso x.hom := hx
    have : IsIso y.hom := hy
    rw [monoidalCategoryStruct_tensorObj_hom]
    infer_instance

end CategoryTheory.Inserter
