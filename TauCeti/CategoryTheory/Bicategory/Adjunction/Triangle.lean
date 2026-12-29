/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The right triangle identity from the left one, by the unit

Let `η : 𝟙 a ⟶ f ≫ g` and `ε : g ≫ f ⟶ 𝟙 b` be 2-morphisms of a bicategory that satisfy the left
triangle identity. Then `η` does not change when it is followed by the composite of the right
triangle identity. So if endomorphisms `t` of `g` are determined by `η ≫ f ◁ t`, for instance
because `η` is the unit of an adjunction with another counit, then the right triangle identity
holds too.

This is the mirror image, for the unit, of
`CategoryTheory.Bicategory.right_triangle_of_left_triangle_of_injective`, where endomorphisms `t` of
`g` are determined by `t ▷ f ≫ ε`. A monoidal category is a bicategory with one object
(`CategoryTheory.MonoidalSingleObj`), and there these are statements about exact pairings.

## Main declarations

* `CategoryTheory.Bicategory.unit_comp_whiskerLeft_rightZigzag`: the unit absorbs the composite of
  the right triangle identity.
* `CategoryTheory.Bicategory.right_triangle_of_left_triangle_of_injective_unit`: the right triangle
  identity follows if `t ↦ η ≫ f ◁ t` is injective on the endomorphisms of `g`.
-/

public section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- If `η` and `ε` satisfy the left triangle identity, then `η` absorbs the composite of the right
triangle identity, as an endomorphism of `g`. -/
theorem unit_comp_whiskerLeft_rightZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv) :
    η ≫ f ◁ ((ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom) = η := by
  calc
    _ = 𝟙 (𝟙 a) ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 (f ≫ g) := by
      dsimp only [rightZigzag]
      bicategory
    _ = 𝟙 (𝟙 a) ⊗≫ (𝟙 a ◁ η ≫ η ▷ (f ≫ g)) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 (f ≫ g) := by
      rw [whisker_exchange]
    _ = η ⊗≫ leftZigzag η ε ▷ g ⊗≫ 𝟙 (f ≫ g) := by
      dsimp only [leftZigzag]
      bicategory
    _ = η := by
      rw [h]
      bicategory

/-- If `η` and `ε` satisfy the left triangle identity and the map `t ↦ η ≫ f ◁ t` from
endomorphisms of `g` to 2-morphisms `𝟙 a ⟶ f ≫ g` is injective, then they satisfy the right
triangle identity. -/
theorem right_triangle_of_left_triangle_of_injective_unit (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (hinj : Function.Injective fun t : g ⟶ g => η ≫ f ◁ t) :
    rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  have key : (ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom = 𝟙 g :=
    hinj (by simpa using unit_comp_whiskerLeft_rightZigzag η ε h)
  rw [← cancel_epi (ρ_ g).inv, ← cancel_mono (λ_ g).hom, Category.assoc, key]
  simp

end CategoryTheory.Bicategory
