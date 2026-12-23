/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Structure isomorphisms whiskered on the right, after reassociation

Let `N` be an object of a monoidal category. A tensor product of several objects with `N` on the
right can be mapped to another object one factor at a time, starting from the right, after moving
the brackets to the right. The lemmas of this file say that such composites are compatible with the
associators and unitors of the other factors, whiskered with `N`. For the right unitor this is
Mathlib's `CategoryTheory.MonoidalCategory.triangle_assoc`.

They are the naturality conditions in the proof of coherence by normalization, where the maps to
the other objects are the isomorphisms to normal forms.
-/

public section

namespace CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {x y z N A B D : C}

/-- The associator, whiskered with `N` on the right, is compatible with applying `a`, `b` and `c`
to the factors `z`, `y` and `x` in turn. -/
theorem associator_hom_whiskerRight_comp (a : z ⊗ N ⟶ A) (b : y ⊗ A ⟶ B) (c : x ⊗ B ⟶ D) :
    (α_ x y z).hom ▷ N ≫ (α_ x (y ⊗ z) N).hom ≫ x ◁ ((α_ y z N).hom ≫ y ◁ a ≫ b) ≫ c =
      (α_ (x ⊗ y) z N).hom ≫ (x ⊗ y) ◁ a ≫ (α_ x y A).hom ≫ x ◁ b ≫ c := by
  simp

/-- The inverse associator, whiskered with `N` on the right, is compatible with applying `a`, `b`
and `c` to the factors `z`, `y` and `x` in turn. -/
theorem associator_inv_whiskerRight_comp (a : z ⊗ N ⟶ A) (b : y ⊗ A ⟶ B) (c : x ⊗ B ⟶ D) :
    (α_ x y z).inv ▷ N ≫ (α_ (x ⊗ y) z N).hom ≫ (x ⊗ y) ◁ a ≫ (α_ x y A).hom ≫ x ◁ b ≫ c =
      (α_ x (y ⊗ z) N).hom ≫ x ◁ ((α_ y z N).hom ≫ y ◁ a ≫ b) ≫ c := by
  simp

/-- The left unitor, whiskered with `N` on the right, is compatible with a morphism from
`x ⊗ N`. -/
theorem leftUnitor_hom_whiskerRight_comp (a : x ⊗ N ⟶ A) :
    (λ_ x).hom ▷ N ≫ a = (α_ (𝟙_ C) x N).hom ≫ 𝟙_ C ◁ a ≫ (λ_ A).hom := by
  simp

/-- The inverse left unitor, whiskered with `N` on the right, is compatible with a morphism from
`x ⊗ N`. -/
theorem leftUnitor_inv_whiskerRight_comp (a : x ⊗ N ⟶ A) :
    (λ_ x).inv ▷ N ≫ (α_ (𝟙_ C) x N).hom ≫ 𝟙_ C ◁ a ≫ (λ_ A).hom = a := by
  simp

/-- The inverse right unitor, whiskered with `N` on the right, is compatible with a morphism from
`x ⊗ N`. For the right unitor see Mathlib's `CategoryTheory.MonoidalCategory.triangle_assoc`. -/
theorem rightUnitor_inv_whiskerRight_comp (a : x ⊗ N ⟶ A) :
    (ρ_ x).inv ▷ N ≫ (α_ x (𝟙_ C) N).hom ≫ x ◁ (λ_ N).hom ≫ a = a := by
  simp

end CategoryTheory.MonoidalCategory
