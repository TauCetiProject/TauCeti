/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The monoidal structure on an inserter

Let `F G : C ⥤ D` be functors between monoidal categories, `F` oplax monoidal and `G` lax monoidal.
The inserter `CategoryTheory.Inserter F G`, whose objects are the pairs `(X, a : F X ⟶ G X)`, is
then monoidal. The tensor product of `(X, a)` and `(Y, b)` is `X ⊗ Y` with

`F (X ⊗ Y) ⟶ F X ⊗ F Y ⟶ G X ⊗ G Y ⟶ G (X ⊗ Y)`,

the middle map being `a ⊗ b`, and the unit is the unit of `C` with `F (𝟙_ C) ⟶ 𝟙_ D ⟶ G (𝟙_ C)`.
The associator and the unitors are those of `C`, so the projection to `C` is monoidal. If `F` is
braided and `G` is lax braided, the inserter is braided, and it is symmetric if `C` is.

For `F` and `G` two extensions of scalars this is the tensor product of modules with a linearized
Frobenius, `φ_{M ⊗ N} = φ_M ⊗ φ_N`.

## Main declarations

* The `MonoidalCategory`, `BraidedCategory` and `SymmetricCategory` instances on
  `CategoryTheory.Inserter F G`.
* `CategoryTheory.Inserter.tensorObj_hom`, `CategoryTheory.Inserter.tensorUnit_hom`: the structure
  maps of the tensor product and of the unit.
* The `Functor.Monoidal` instance on `CategoryTheory.Inserter.proj F G`.
-/

public section

noncomputable section

namespace CategoryTheory.Inserter

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D} [F.OplaxMonoidal] [G.LaxMonoidal]

/-- The tensor product of two morphisms of the inserter commutes with the structure maps. -/
theorem tensorHom_comm {X X' Y Y' : Inserter F G} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (f.hom ⊗ₘ g.hom) ≫ δ F X'.obj Y'.obj ≫ (X'.hom ⊗ₘ Y'.hom) ≫ μ G X'.obj Y'.obj =
      (δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ≫ G.map (f.hom ⊗ₘ g.hom) := by
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, comm, comm, Category.assoc,
    Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc]

/-- The associator of `C` commutes with the structure maps of threefold tensor products. -/
theorem associator_comm (X Y Z : Inserter F G) :
    F.map (α_ X.obj Y.obj Z.obj).hom ≫ δ F X.obj (Y.obj ⊗ Z.obj) ≫
        (X.hom ⊗ₘ (δ F Y.obj Z.obj ≫ (Y.hom ⊗ₘ Z.hom) ≫ μ G Y.obj Z.obj)) ≫
          μ G X.obj (Y.obj ⊗ Z.obj) =
      (δ F (X.obj ⊗ Y.obj) Z.obj ≫
        ((δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ⊗ₘ Z.hom) ≫
          μ G (X.obj ⊗ Y.obj) Z.obj) ≫ G.map (α_ X.obj Y.obj Z.obj).hom := by
  have h₁ : X.hom ⊗ₘ (δ F Y.obj Z.obj ≫ (Y.hom ⊗ₘ Z.hom) ≫ μ G Y.obj Z.obj) =
      F.obj X.obj ◁ δ F Y.obj Z.obj ≫ (X.hom ⊗ₘ (Y.hom ⊗ₘ Z.hom)) ≫
        G.obj X.obj ◁ μ G Y.obj Z.obj := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h₂ : (δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ⊗ₘ Z.hom =
      δ F X.obj Y.obj ▷ F.obj Z.obj ≫ ((X.hom ⊗ₘ Y.hom) ⊗ₘ Z.hom) ≫
        μ G X.obj Y.obj ▷ G.obj Z.obj := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [h₁, h₂]
  simp only [Category.assoc]
  rw [associativity G, ← Functor.OplaxMonoidal.associativity_assoc F,
    associator_naturality_assoc]

/-- The left unitor of `C` commutes with the structure maps. -/
theorem leftUnitor_comm (X : Inserter F G) :
    F.map (λ_ X.obj).hom ≫ X.hom =
      (δ F (𝟙_ C) X.obj ≫ ((η F ≫ ε G) ⊗ₘ X.hom) ≫ μ G (𝟙_ C) X.obj) ≫ G.map (λ_ X.obj).hom := by
  have h : (η F ≫ ε G) ⊗ₘ X.hom = η F ▷ F.obj X.obj ≫ 𝟙_ D ◁ X.hom ≫ ε G ▷ G.obj X.obj := by
    rw [whisker_exchange, ← comp_whiskerRight_assoc, tensorHom_def]
  rw [h]
  simp only [Category.assoc]
  rw [← left_unitality G, leftUnitor_naturality, ← left_unitality_hom F]
  simp only [Category.assoc]

/-- The right unitor of `C` commutes with the structure maps. -/
theorem rightUnitor_comm (X : Inserter F G) :
    F.map (ρ_ X.obj).hom ≫ X.hom =
      (δ F X.obj (𝟙_ C) ≫ (X.hom ⊗ₘ (η F ≫ ε G)) ≫ μ G X.obj (𝟙_ C)) ≫ G.map (ρ_ X.obj).hom := by
  have h : X.hom ⊗ₘ (η F ≫ ε G) = F.obj X.obj ◁ η F ≫ X.hom ▷ 𝟙_ D ≫ G.obj X.obj ◁ ε G := by
    rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc, tensorHom_def']
  rw [h]
  simp only [Category.assoc]
  rw [← right_unitality G, rightUnitor_naturality, ← right_unitality_hom F]
  simp only [Category.assoc]

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Inserter F G) where
  tensorObj X Y := ⟨δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj⟩
  whiskerLeft X _ _ g := ⟨X.obj ◁ g.hom, by
    simpa using tensorHom_comm (𝟙 X) g⟩
  whiskerRight f Y := ⟨f.hom ▷ Y.obj, by
    simpa using tensorHom_comm f (𝟙 Y)⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, tensorHom_comm f g⟩
  tensorUnit := ⟨η F ≫ ε G⟩
  associator X Y Z := mkIso (α_ X.obj Y.obj Z.obj) (associator_comm X Y Z)
  leftUnitor X := mkIso (λ_ X.obj) (leftUnitor_comm X)
  rightUnitor X := mkIso (ρ_ X.obj) (rightUnitor_comm X)

@[simp] theorem tensorObj_obj (X Y : Inserter F G) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := (rfl)

@[simp] theorem tensorUnit_obj : (𝟙_ (Inserter F G)).obj = 𝟙_ C := (rfl)

/-- The structure map of a tensor product: `F (X ⊗ Y) ⟶ F X ⊗ F Y ⟶ G X ⊗ G Y ⟶ G (X ⊗ Y)`. -/
theorem tensorObj_hom (X Y : Inserter F G) :
    (X ⊗ Y).hom = δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj := (rfl)

/-- The structure map of the unit: `F (𝟙_ C) ⟶ 𝟙_ D ⟶ G (𝟙_ C)`. -/
theorem tensorUnit_hom : (𝟙_ (Inserter F G)).hom = η F ≫ ε G := (rfl)

@[simp] theorem tensorHom_hom {X X' Y Y' : Inserter F G} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := (rfl)

@[simp] theorem whiskerLeft_hom (X : Inserter F G) {Y Y' : Inserter F G} (g : Y ⟶ Y') :
    (X ◁ g).hom = X.obj ◁ g.hom := (rfl)

@[simp] theorem whiskerRight_hom {X X' : Inserter F G} (f : X ⟶ X') (Y : Inserter F G) :
    (f ▷ Y).hom = f.hom ▷ Y.obj := (rfl)

@[simp] theorem associator_hom_hom (X Y Z : Inserter F G) :
    (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom := (rfl)

@[simp] theorem associator_inv_hom (X Y Z : Inserter F G) :
    (α_ X Y Z).inv.hom = (α_ X.obj Y.obj Z.obj).inv := (rfl)

@[simp] theorem leftUnitor_hom_hom (X : Inserter F G) : (λ_ X).hom.hom = (λ_ X.obj).hom := (rfl)

@[simp] theorem leftUnitor_inv_hom (X : Inserter F G) : (λ_ X).inv.hom = (λ_ X.obj).inv := (rfl)

@[simp] theorem rightUnitor_hom_hom (X : Inserter F G) : (ρ_ X).hom.hom = (ρ_ X.obj).hom := (rfl)

@[simp] theorem rightUnitor_inv_hom (X : Inserter F G) : (ρ_ X).inv.hom = (ρ_ X.obj).inv := (rfl)

variable (F G) in
/-- The projection of the inserter to `C` preserves the tensor product, the unit and the structure
isomorphisms on the nose. -/
def projInducingFunctorData : Monoidal.InducingFunctorData (proj F G) where
  μIso X Y := Iso.refl (X.obj ⊗ Y.obj)
  εIso := Iso.refl (𝟙_ C)
  whiskerLeft_eq X _ _ f := (by simp : X.obj ◁ f.hom = 𝟙 _ ≫ X.obj ◁ f.hom ≫ 𝟙 _)
  whiskerRight_eq f Y := (by simp : f.hom ▷ Y.obj = 𝟙 _ ≫ f.hom ▷ Y.obj ≫ 𝟙 _)
  tensorHom_eq f g := (by simp : f.hom ⊗ₘ g.hom = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _)
  associator_eq X Y Z := (by simp : (α_ X.obj Y.obj Z.obj).hom =
    (𝟙 _ ≫ (𝟙 (X.obj ⊗ Y.obj) ⊗ₘ 𝟙 Z.obj)) ≫ (α_ X.obj Y.obj Z.obj).hom ≫
      (𝟙 X.obj ⊗ₘ 𝟙 (Y.obj ⊗ Z.obj)) ≫ 𝟙 _)
  leftUnitor_eq X := (by simp : (λ_ X.obj).hom =
    (𝟙 _ ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X.obj)) ≫ (λ_ X.obj).hom)
  rightUnitor_eq X := (by simp : (ρ_ X.obj).hom =
    (𝟙 _ ≫ (𝟙 X.obj ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X.obj).hom)

/-- The inserter of an oplax monoidal functor and a lax monoidal functor is monoidal, with the
tensor product, unit and structure isomorphisms of `C`. -/
instance instMonoidalCategory : MonoidalCategory (Inserter F G) :=
  Monoidal.induced (proj F G) (projInducingFunctorData F G)

/-- The projection of the inserter to `C` is monoidal. -/
instance instMonoidalProj : (proj F G).Monoidal :=
  Monoidal.fromInducedMonoidal (proj F G) (projInducingFunctorData F G)

section Braided

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D}

section

variable [BraidedCategory C] [BraidedCategory D] [F.Braided] [G.LaxBraided]

/-- The braiding of `C` commutes with the structure maps of tensor products. -/
theorem braiding_comm (X Y : Inserter F G) :
    F.map (β_ X.obj Y.obj).hom ≫ δ F Y.obj X.obj ≫ (Y.hom ⊗ₘ X.hom) ≫ μ G Y.obj X.obj =
      (δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ≫
        G.map (β_ X.obj Y.obj).hom := by
  simp only [Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]

/-- The inserter of a braided functor and a lax braided functor is braided, with the braiding of
`C`. -/
instance instBraidedCategory : BraidedCategory (Inserter F G) where
  braiding X Y := mkIso (β_ X.obj Y.obj) (braiding_comm X Y)
  braiding_naturality_right X _ _ f := hom_ext
    (BraidedCategory.braiding_naturality_right X.obj f.hom)
  braiding_naturality_left f Z := hom_ext (BraidedCategory.braiding_naturality_left f.hom Z.obj)
  hexagon_forward X Y Z := hom_ext (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z := hom_ext (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)

@[simp] theorem braiding_hom_hom (X Y : Inserter F G) :
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom := (rfl)

@[simp] theorem braiding_inv_hom (X Y : Inserter F G) :
    (β_ X Y).inv.hom = (β_ X.obj Y.obj).inv := (rfl)

end

/-- The inserter of a braided functor and a lax braided functor out of a symmetric monoidal
category is symmetric. -/
instance instSymmetricCategory [SymmetricCategory C] [BraidedCategory D]
    [F.Braided] [G.LaxBraided] : SymmetricCategory (Inserter F G) where
  symmetry X Y := hom_ext (SymmetricCategory.symmetry X.obj Y.obj)

end Braided

end CategoryTheory.Inserter
