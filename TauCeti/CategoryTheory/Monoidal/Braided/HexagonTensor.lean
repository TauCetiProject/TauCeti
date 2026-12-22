/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Hexagons at tensor products

Let `X` be an object of a monoidal category and `β Y : X ⊗ Y ⟶ Y ⊗ X` a natural family of
morphisms, for which no hexagon is assumed. The hexagon of `β` at `(A, B)` expresses `β (A ⊗ B)`
through `β A` and `β B`. This file shows that the hexagons at the two bracketings of three objects
imply each other: given the hexagons at `(A, B)` and at `(B, D)`, the hexagon at `(A ⊗ B, D)` holds
if and only if the hexagon at `(A, B ⊗ D)` does. The same is proved for families
`Y ⊗ Z ⟶ Z ⊗ Y`.

These are the steps by which the hexagons of a braiding reduce to those with a generating object in
one slot. If the hexagons are known when the last slot is a generator `D`, then they are known at
`(B, D)` and at `(A ⊗ B, D)`; the hexagon at `(A, B)` is the induction hypothesis, and the one at
`(A, B ⊗ D)` follows.

## Main results

* `CategoryTheory.MonoidalCategory.hexagon_forward_tensor_iff`: the statement for the hexagon that
  moves `X` past a tensor product.
* `CategoryTheory.MonoidalCategory.hexagon_reverse_tensor_iff`: the statement for the hexagon that
  moves a tensor product past `Z`.
* `CategoryTheory.MonoidalCategory.hexagon_forward_tensorUnit_right` and its three variants: if the
  family is the canonical isomorphism at the tensor unit, then the hexagons with the unit in one of
  the two slots of the tensor product hold. For invertible families this value at the unit follows
  from the hexagon at `(𝟙_ C, 𝟙_ C)`, as in `CategoryTheory.HalfBraiding.β_tensorUnit_hom`; here the
  family need not be invertible, so it is a hypothesis.
-/

public section

namespace CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Forward hexagons at tensor products.** Let `β Y : X ⊗ Y ⟶ Y ⊗ X` be natural in `Y`. If the
forward hexagon holds at `(A, B)` and at `(B, D)`, then it holds at `(A ⊗ B, D)` if and only if it
holds at `(A, B ⊗ D)`. -/
theorem hexagon_forward_tensor_iff {X : C} (β : ∀ Y, X ⊗ Y ⟶ Y ⊗ X)
    (hβ : ∀ {Y Z : C} (f : Y ⟶ Z), X ◁ f ≫ β Z = β Y ≫ f ▷ X) {A B D : C}
    (hAB : (α_ X A B).hom ≫ β (A ⊗ B) ≫ (α_ A B X).hom =
      β A ▷ B ≫ (α_ A X B).hom ≫ A ◁ β B)
    (hBD : (α_ X B D).hom ≫ β (B ⊗ D) ≫ (α_ B D X).hom =
      β B ▷ D ≫ (α_ B X D).hom ≫ B ◁ β D) :
    (α_ X (A ⊗ B) D).hom ≫ β ((A ⊗ B) ⊗ D) ≫ (α_ (A ⊗ B) D X).hom =
        β (A ⊗ B) ▷ D ≫ (α_ (A ⊗ B) X D).hom ≫ (A ⊗ B) ◁ β D ↔
      (α_ X A (B ⊗ D)).hom ≫ β (A ⊗ (B ⊗ D)) ≫ (α_ A (B ⊗ D) X).hom =
        β A ▷ (B ⊗ D) ≫ (α_ A X (B ⊗ D)).hom ≫ A ◁ β (B ⊗ D) := by
  -- Solve each hexagon for the morphism at the tensor product.
  have solve (Y Z : C) (g : (X ⊗ Y) ⊗ Z ⟶ Y ⊗ (Z ⊗ X)) :
      (α_ X Y Z).hom ≫ β (Y ⊗ Z) ≫ (α_ Y Z X).hom = g ↔
        β (Y ⊗ Z) = (α_ X Y Z).inv ≫ g ≫ (α_ Y Z X).inv := by
    rw [← Iso.eq_inv_comp, ← Iso.eq_comp_inv, Category.assoc]
  rw [solve] at hAB hBD
  rw [solve, solve]
  -- The two composites through `β A`, `β B` and `β D` agree up to the associator of `A`, `B`, `D`.
  have key : ((α_ X (A ⊗ B) D).inv ≫ (β (A ⊗ B) ▷ D ≫ (α_ (A ⊗ B) X D).hom ≫ (A ⊗ B) ◁ β D) ≫
        (α_ (A ⊗ B) D X).inv) ≫ (α_ A B D).hom ▷ X =
      X ◁ (α_ A B D).hom ≫ (α_ X A (B ⊗ D)).inv ≫
        (β A ▷ (B ⊗ D) ≫ (α_ A X (B ⊗ D)).hom ≫ A ◁ β (B ⊗ D)) ≫ (α_ A (B ⊗ D) X).inv := by
    rw [hAB, hBD]
    monoidal
  rw [← cancel_mono ((α_ A B D).hom ▷ X), key, ← hβ, cancel_epi]

/-- If `β (𝟙_ C)` is the canonical isomorphism, then the forward hexagon holds at `(A, 𝟙_ C)`. -/
theorem hexagon_forward_tensorUnit_right {X : C} (β : ∀ Y, X ⊗ Y ⟶ Y ⊗ X)
    (hβ : ∀ {Y Z : C} (f : Y ⟶ Z), X ◁ f ≫ β Z = β Y ≫ f ▷ X)
    (h : β (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv) (A : C) :
    (α_ X A (𝟙_ C)).hom ≫ β (A ⊗ 𝟙_ C) ≫ (α_ A (𝟙_ C) X).hom =
      β A ▷ 𝟙_ C ≫ (α_ A X (𝟙_ C)).hom ≫ A ◁ β (𝟙_ C) := by
  have hA : β (A ⊗ 𝟙_ C) = X ◁ (ρ_ A).hom ≫ β A ≫ (ρ_ A).inv ▷ X := by
    rw [← hβ, whiskerLeft_hom_inv_assoc]
  rw [hA, h]
  monoidal

/-- If `β (𝟙_ C)` is the canonical isomorphism, then the forward hexagon holds at `(𝟙_ C, A)`. -/
theorem hexagon_forward_tensorUnit_left {X : C} (β : ∀ Y, X ⊗ Y ⟶ Y ⊗ X)
    (hβ : ∀ {Y Z : C} (f : Y ⟶ Z), X ◁ f ≫ β Z = β Y ≫ f ▷ X)
    (h : β (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv) (A : C) :
    (α_ X (𝟙_ C) A).hom ≫ β (𝟙_ C ⊗ A) ≫ (α_ (𝟙_ C) A X).hom =
      β (𝟙_ C) ▷ A ≫ (α_ (𝟙_ C) X A).hom ≫ 𝟙_ C ◁ β A := by
  have hA : β (𝟙_ C ⊗ A) = X ◁ (λ_ A).hom ≫ β A ≫ (λ_ A).inv ▷ X := by
    rw [← hβ, whiskerLeft_hom_inv_assoc]
  rw [hA, h]
  monoidal

/-- **Reverse hexagons at tensor products.** Let `β Y : Y ⊗ Z ⟶ Z ⊗ Y` be natural in `Y`. If the
reverse hexagon holds at `(A, B)` and at `(B, D)`, then it holds at `(A ⊗ B, D)` if and only if it
holds at `(A, B ⊗ D)`. -/
theorem hexagon_reverse_tensor_iff {Z : C} (β : ∀ Y, Y ⊗ Z ⟶ Z ⊗ Y)
    (hβ : ∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ β Y = β X ≫ Z ◁ f) {A B D : C}
    (hAB : (α_ A B Z).inv ≫ β (A ⊗ B) ≫ (α_ Z A B).inv =
      A ◁ β B ≫ (α_ A Z B).inv ≫ β A ▷ B)
    (hBD : (α_ B D Z).inv ≫ β (B ⊗ D) ≫ (α_ Z B D).inv =
      B ◁ β D ≫ (α_ B Z D).inv ≫ β B ▷ D) :
    (α_ (A ⊗ B) D Z).inv ≫ β ((A ⊗ B) ⊗ D) ≫ (α_ Z (A ⊗ B) D).inv =
        (A ⊗ B) ◁ β D ≫ (α_ (A ⊗ B) Z D).inv ≫ β (A ⊗ B) ▷ D ↔
      (α_ A (B ⊗ D) Z).inv ≫ β (A ⊗ (B ⊗ D)) ≫ (α_ Z A (B ⊗ D)).inv =
        A ◁ β (B ⊗ D) ≫ (α_ A Z (B ⊗ D)).inv ≫ β A ▷ (B ⊗ D) := by
  have solve (X Y : C) (g : X ⊗ (Y ⊗ Z) ⟶ (Z ⊗ X) ⊗ Y) :
      (α_ X Y Z).inv ≫ β (X ⊗ Y) ≫ (α_ Z X Y).inv = g ↔
        β (X ⊗ Y) = (α_ X Y Z).hom ≫ g ≫ (α_ Z X Y).hom := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  rw [solve] at hAB hBD
  rw [solve, solve]
  have key : ((α_ (A ⊗ B) D Z).hom ≫ ((A ⊗ B) ◁ β D ≫ (α_ (A ⊗ B) Z D).inv ≫ β (A ⊗ B) ▷ D) ≫
        (α_ Z (A ⊗ B) D).hom) ≫ Z ◁ (α_ A B D).hom =
      (α_ A B D).hom ▷ Z ≫ (α_ A (B ⊗ D) Z).hom ≫
        (A ◁ β (B ⊗ D) ≫ (α_ A Z (B ⊗ D)).inv ≫ β A ▷ (B ⊗ D)) ≫ (α_ Z A (B ⊗ D)).hom := by
    rw [hAB, hBD]
    monoidal
  rw [← cancel_mono (Z ◁ (α_ A B D).hom), key, ← hβ, cancel_epi]

/-- If `β (𝟙_ C)` is the canonical isomorphism, then the reverse hexagon holds at `(𝟙_ C, A)`. -/
theorem hexagon_reverse_tensorUnit_left {Z : C} (β : ∀ Y, Y ⊗ Z ⟶ Z ⊗ Y)
    (hβ : ∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ β Y = β X ≫ Z ◁ f)
    (h : β (𝟙_ C) = (λ_ Z).hom ≫ (ρ_ Z).inv) (A : C) :
    (α_ (𝟙_ C) A Z).inv ≫ β (𝟙_ C ⊗ A) ≫ (α_ Z (𝟙_ C) A).inv =
      𝟙_ C ◁ β A ≫ (α_ (𝟙_ C) Z A).inv ≫ β (𝟙_ C) ▷ A := by
  have hA : β (𝟙_ C ⊗ A) = (λ_ A).hom ▷ Z ≫ β A ≫ Z ◁ (λ_ A).inv := by
    rw [← hβ, hom_inv_whiskerRight_assoc]
  rw [hA, h]
  monoidal

/-- If `β (𝟙_ C)` is the canonical isomorphism, then the reverse hexagon holds at `(A, 𝟙_ C)`. -/
theorem hexagon_reverse_tensorUnit_right {Z : C} (β : ∀ Y, Y ⊗ Z ⟶ Z ⊗ Y)
    (hβ : ∀ {X Y : C} (f : X ⟶ Y), f ▷ Z ≫ β Y = β X ≫ Z ◁ f)
    (h : β (𝟙_ C) = (λ_ Z).hom ≫ (ρ_ Z).inv) (A : C) :
    (α_ A (𝟙_ C) Z).inv ≫ β (A ⊗ 𝟙_ C) ≫ (α_ Z A (𝟙_ C)).inv =
      A ◁ β (𝟙_ C) ≫ (α_ A Z (𝟙_ C)).inv ≫ β A ▷ 𝟙_ C := by
  have hA : β (A ⊗ 𝟙_ C) = (ρ_ A).hom ▷ Z ≫ β A ≫ Z ◁ (ρ_ A).inv := by
    rw [← hβ, hom_inv_whiskerRight_assoc]
  rw [hA, h]
  monoidal

end CategoryTheory.MonoidalCategory
