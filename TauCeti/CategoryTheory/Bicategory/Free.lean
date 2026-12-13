/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Free
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Non-strictness of free bicategories

The 1-cells of a free bicategory retain their formal identities and parentheses. Composing
any 1-cell on the left or right with a formal identity changes the 1-cell, and three composable
1-cells have unequal left- and right-associated composites, although the unitors and associator
give isomorphisms between them. Consequently every free bicategory with an object fails to be
strict: even its formal identity does not satisfy the strict left identity law.

This distinction explains the strictness hypothesis when extracting ordinary double
categories from represented path double categories.

The construction used here is Yuma Mizuno's `CategoryTheory.FreeBicategory` in Mathlib.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 3.13.
-/

public section

universe v u

namespace CategoryTheory.FreeBicategory

open Bicategory

variable {Q : Type u} [Quiver.{v} Q]

private def Hom.size {a b : Q} : Hom a b → ℕ
  | .of _ => 1
  | .id _ => 1
  | .comp f g => f.size + g.size + 1

private theorem Hom.size_comp {a b c : FreeBicategory Q} (f : a ⟶ b) (g : b ⟶ c) :
    Hom.size (f ≫ g) = Hom.size f + Hom.size g + 1 := by
  simp only [← comp_def, Hom.size]

/-- Composing a 1-cell on the left with a formal identity yields a distinct 1-cell. -/
theorem Hom.id_comp_ne {a b : FreeBicategory Q} (f : a ⟶ b) : 𝟙 a ≫ f ≠ f := fun e ↦ by
  have hs := (Hom.size_comp (𝟙 a) f).symm.trans (congrArg Hom.size e)
  omega

/-- Composing a 1-cell on the right with a formal identity yields a distinct 1-cell. -/
theorem Hom.comp_id_ne {a b : FreeBicategory Q} (f : a ⟶ b) : f ≫ 𝟙 b ≠ f := fun e ↦ by
  have hs := (Hom.size_comp f (𝟙 b)).symm.trans (congrArg Hom.size e)
  omega

/-- Formal composites of three 1-cells retain their different parentheses. -/
theorem Hom.comp_comp_ne_comp_comp {a b c d : FreeBicategory Q}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (f ≫ g) ≫ h ≠ f ≫ (g ≫ h) := by
  intro e
  simp only [← comp_def] at e
  injection e with _ hbc _ hfg
  subst c
  have hs := (Hom.size_comp f g).symm.trans (congrArg Hom.size (eq_of_heq hfg))
  omega

/-- A free bicategory with an object is not strict: even the formal identity fails the
strict left identity law. -/
theorem not_strict (a : FreeBicategory Q) : ¬ Bicategory.Strict (FreeBicategory Q) :=
  fun h ↦ Hom.id_comp_ne (𝟙 a) (h.id_comp (𝟙 a))

end CategoryTheory.FreeBicategory
