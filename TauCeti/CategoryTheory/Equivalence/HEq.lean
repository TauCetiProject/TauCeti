/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Extensionality for equivalences of categories

This module provides an extensionality theorem `CategoryTheory.Equivalence.hext` for ordinary
equivalences of categories `C ≌ D` whose forward and inverse functors are equal and whose unit
and counit forward morphisms agree heterogeneously.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Equivalence

/-- Two equivalences of categories are equal when their forward and inverse functors agree and
the forward maps of their unit and counit isomorphisms agree heterogeneously. -/
theorem hext {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {e₁ e₂ : C ≌ D} (hf : e₁.functor = e₂.functor) (hi : e₁.inverse = e₂.inverse)
    (hu : HEq e₁.unitIso.hom e₂.unitIso.hom)
    (hc : HEq e₁.counitIso.hom e₂.counitIso.hom) : e₁ = e₂ := by
  rcases e₁ with ⟨f₁, g₁, u₁, c₁, t₁⟩
  rcases e₂ with ⟨f₂, g₂, u₂, c₂, t₂⟩
  dsimp only at hf hi
  subst hf hi
  obtain rfl := Iso.ext (eq_of_heq hu)
  obtain rfl := Iso.ext (eq_of_heq hc)
  rfl

end CategoryTheory.Equivalence
