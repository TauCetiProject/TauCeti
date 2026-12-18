/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# Basic lemmas for functors

This module provides `CategoryTheory.Functor.comp_square` for horizontally composing strictly
commuting squares of functors and `CategoryTheory.Functor.inv_comp_map_comp` for
transporting a factorization along isomorphisms.
-/

public section

namespace CategoryTheory.Functor

/-- Horizontally compose two strictly commuting squares of functors. -/
lemma comp_square {𝒮 𝒯 𝒰 𝒳 𝒴 𝒵 : Type*}
    [Category* 𝒮] [Category* 𝒯] [Category* 𝒰]
    [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
    {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {r : 𝒵 ⥤ 𝒰}
    {F₁ : 𝒳 ⥤ 𝒴} {F₂ : 𝒴 ⥤ 𝒵} {f₁ : 𝒮 ⥤ 𝒯} {f₂ : 𝒯 ⥤ 𝒰}
    (w₁ : F₁ ⋙ q = p ⋙ f₁) (w₂ : F₂ ⋙ r = q ⋙ f₂) :
    (F₁ ⋙ F₂) ⋙ r = p ⋙ (f₁ ⋙ f₂) := by
  calc (F₁ ⋙ F₂) ⋙ r
    _ = F₁ ⋙ (F₂ ⋙ r) := rfl
    _ = F₁ ⋙ (q ⋙ f₂) := congrArg (F₁ ⋙ ·) w₂
    _ = (F₁ ⋙ q) ⋙ f₂ := rfl
    _ = (p ⋙ f₁) ⋙ f₂ := congrArg (· ⋙ f₂) w₁
    _ = p ⋙ (f₁ ⋙ f₂) := rfl

/-- Transport a factorization along a functor and a commutative square whose vertical
arrows are isomorphisms. -/
theorem inv_comp_map_comp {C : Type*} {D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (hab : a ≫ b = c)
    {X' Z' : D} (e₁ : F.obj X ≅ X') (e₂ : F.obj Z ≅ Z')
    {d : X' ⟶ Z'} (hnat : F.map c ≫ e₂.hom = e₁.hom ≫ d) :
    (e₁.inv ≫ F.map a) ≫ (F.map b ≫ e₂.hom) = d := by
  rw [Category.assoc, Iso.inv_comp_eq, ← Category.assoc, ← F.map_comp, hab, hnat]

end CategoryTheory.Functor
