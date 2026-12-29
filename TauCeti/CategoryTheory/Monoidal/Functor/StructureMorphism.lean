/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# Tensor products of morphisms from an oplax to a lax monoidal functor

Let `F : A ⥤ D` be an oplax monoidal functor and `G : C ⥤ D` a lax monoidal functor. Two morphisms
`x : F X ⟶ G X'` and `y : F Y ⟶ G Y'` have the tensor product
`F (X ⊗ Y) ⟶ F X ⊗ F Y ⟶ G X' ⊗ G Y' ⟶ G (X' ⊗ Y')`, and the unit is `F 𝟙 ⟶ 𝟙 ⟶ G 𝟙`. This file
shows that this tensor product is compatible with commutative squares, with the associators, the
unitors and the braidings. These are the coherence squares of the monoidal structures on inserters
and on categorical pullbacks, whose objects carry such morphisms.

## Main results

* `CategoryTheory.Functor.map_tensorHom_comp_δ_tensorHom_μ`: the tensor product of two commutative
  squares commutes.
* `CategoryTheory.Functor.map_associator_hom_comp_δ_tensorHom_μ`: compatibility with associators.
* `CategoryTheory.Functor.map_leftUnitor_hom_comp` and
  `CategoryTheory.Functor.map_rightUnitor_hom_comp`: compatibility with unitors.
* `CategoryTheory.Functor.map_braiding_hom_comp_δ_tensorHom_μ`: compatibility with braidings.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [MonoidalCategory A] [MonoidalCategory C] [MonoidalCategory D]
  {F : A ⥤ D} {G : C ⥤ D} [F.OplaxMonoidal] [G.LaxMonoidal]

/-- If the squares of `(f₁, g₁)` and `(f₂, g₂)` from `x₁`, `x₂` to `y₁`, `y₂` commute, then so does
the square of `(f₁ ⊗ f₂, g₁ ⊗ g₂)` between the tensor products. -/
theorem map_tensorHom_comp_δ_tensorHom_μ {X₁ X₂ Y₁ Y₂ : A} {X₁' X₂' Y₁' Y₂' : C}
    {x₁ : F.obj X₁ ⟶ G.obj X₁'} {x₂ : F.obj X₂ ⟶ G.obj X₂'}
    {y₁ : F.obj Y₁ ⟶ G.obj Y₁'} {y₂ : F.obj Y₂ ⟶ G.obj Y₂'}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ : X₁' ⟶ Y₁'} {g₂ : X₂' ⟶ Y₂'}
    (h₁ : F.map f₁ ≫ y₁ = x₁ ≫ G.map g₁) (h₂ : F.map f₂ ≫ y₂ = x₂ ≫ G.map g₂) :
    F.map (f₁ ⊗ₘ f₂) ≫ δ F Y₁ Y₂ ≫ (y₁ ⊗ₘ y₂) ≫ μ G Y₁' Y₂' =
      (δ F X₁ X₂ ≫ (x₁ ⊗ₘ x₂) ≫ μ G X₁' X₂') ≫ G.map (g₁ ⊗ₘ g₂) := by
  simp only [Category.assoc, ← δ_natural_assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, h₁, h₂]

/-- The two iterated tensor products of three morphisms agree up to the associators. -/
theorem map_associator_hom_comp_δ_tensorHom_μ {X Y Z : A} {X' Y' Z' : C}
    (x : F.obj X ⟶ G.obj X') (y : F.obj Y ⟶ G.obj Y') (z : F.obj Z ⟶ G.obj Z') :
    F.map (α_ X Y Z).hom ≫ δ F X (Y ⊗ Z) ≫ (x ⊗ₘ (δ F Y Z ≫ (y ⊗ₘ z) ≫ μ G Y' Z')) ≫
        μ G X' (Y' ⊗ Z') =
      (δ F (X ⊗ Y) Z ≫ ((δ F X Y ≫ (x ⊗ₘ y) ≫ μ G X' Y') ⊗ₘ z) ≫ μ G (X' ⊗ Y') Z') ≫
        G.map (α_ X' Y' Z').hom := by
  have hr : x ⊗ₘ (δ F Y Z ≫ (y ⊗ₘ z) ≫ μ G Y' Z') =
      F.obj X ◁ δ F Y Z ≫ (x ⊗ₘ y ⊗ₘ z) ≫ G.obj X' ◁ μ G Y' Z' := by
    rw [← whiskerLeft_comp_tensorHom, ← tensorHom_comp_whiskerLeft]
  have hl : (δ F X Y ≫ (x ⊗ₘ y) ≫ μ G X' Y') ⊗ₘ z =
      δ F X Y ▷ F.obj Z ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ μ G X' Y' ▷ G.obj Z' := by
    rw [← whiskerRight_comp_tensorHom, ← tensorHom_comp_whiskerRight]
  simp only [hr, hl, Category.assoc, LaxMonoidal.associativity]
  rw [← OplaxMonoidal.associativity_assoc, associator_naturality_assoc]

/-- The tensor product of the unit `F 𝟙 ⟶ 𝟙 ⟶ G 𝟙` with `x` is `x` up to the left unitors. -/
theorem map_leftUnitor_hom_comp {X : A} {X' : C} (x : F.obj X ⟶ G.obj X') :
    F.map (λ_ X).hom ≫ x =
      (δ F (𝟙_ A) X ≫ ((η F ≫ ε G) ⊗ₘ x) ≫ μ G (𝟙_ C) X') ≫ G.map (λ_ X').hom := by
  rw [← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc, Category.assoc,
    ← LaxMonoidal.tensorUnit_whiskerLeft_comp_leftUnitor_hom, leftUnitor_naturality]
  simp

/-- The tensor product of `x` with the unit `F 𝟙 ⟶ 𝟙 ⟶ G 𝟙` is `x` up to the right unitors. -/
theorem map_rightUnitor_hom_comp {X : A} {X' : C} (x : F.obj X ⟶ G.obj X') :
    F.map (ρ_ X).hom ≫ x =
      (δ F X (𝟙_ A) ≫ (x ⊗ₘ (η F ≫ ε G)) ≫ μ G X' (𝟙_ C)) ≫ G.map (ρ_ X').hom := by
  rw [← whiskerLeft_comp_tensorHom, Category.assoc, Category.assoc, Category.assoc,
    ← LaxMonoidal.whiskerRight_tensorUnit_comp_rightUnitor_hom, rightUnitor_naturality]
  simp

/-- The tensor products in the two orders agree up to the braidings. -/
theorem map_braiding_hom_comp_δ_tensorHom_μ
    [BraidedCategory A] [BraidedCategory C] [BraidedCategory D]
    {F : A ⥤ D} {G : C ⥤ D} [F.Braided] [G.LaxBraided] {X Y : A} {X' Y' : C}
    (x : F.obj X ⟶ G.obj X') (y : F.obj Y ⟶ G.obj Y') :
    F.map (β_ X Y).hom ≫ δ F Y X ≫ (y ⊗ₘ x) ≫ μ G Y' X' =
      (δ F X Y ≫ (x ⊗ₘ y) ≫ μ G X' Y') ≫ G.map (β_ X' Y').hom := by
  simp only [Category.assoc]
  rw [← δ_braiding_assoc, LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]

end CategoryTheory.Functor
