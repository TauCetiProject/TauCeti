/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The two triangle identities of a pairing

Let `η : 𝟙 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 𝟙` be morphisms of a monoidal category. The triangle identity
on `X` implies that `η` does not change when it is followed by the composite of the triangle
identity on `Y`. If morphisms out of `Y` are determined by their composites with `η`, for instance
because `η` is the coevaluation of an exact pairing with another evaluation, then the triangle
identity on `Y` follows from the one on `X`.

## Main declarations

* `Quiver.Hom.coevaluation_comp_whiskerLeft_triangle`: the coevaluation absorbs the composite of the
  second triangle identity.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If `η` and `ε` satisfy the triangle identity on `X`, then `η` absorbs the composite of the
triangle identity on `Y`, as an endomorphism of `Y`. -/
theorem _root_.Quiver.Hom.coevaluation_comp_whiskerLeft_triangle {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y)
    (ε : Y ⊗ X ⟶ 𝟙_ C)
    (h : η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    η ≫ X ◁ ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom) = η := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ η) ⊗≫ X ◁ ε ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ η ▷ (X ⊗ Y)) ⊗≫ X ◁ ε ▷ Y ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = η ⊗≫ (η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = η := by rw [h]; monoidal

end TauCeti
