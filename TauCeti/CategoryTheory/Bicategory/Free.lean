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

The 1-cells of a free bicategory retain their formal parentheses. Three composable 1-cells
have unequal left- and right-associated composites, although the associator gives an
isomorphism between them. Every free bicategory with an object fails to be strict:
even its formal identity does not satisfy the strict left identity law.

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

/-- Formal composites of three 1-cells retain their different parentheses. -/
theorem Hom.comp_comp_ne_comp_comp {a b c d : FreeBicategory Q}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (f ≫ g) ≫ h ≠ f ≫ (g ≫ h) := by
  intro e
  simp only [← comp_def] at e
  injection e with _ hbc _ hfg
  subst c
  -- Count formal constructors: a composite has more nodes than its left factor.
  let size : {a b : Q} → Hom a b → ℕ :=
    Hom.rec (fun _ => 1) (fun _ => 1) (fun _ _ n m => n + m + 1)
  have hs := congrArg size (eq_of_heq hfg)
  simp only [size] at hs
  omega

/-- A free bicategory with an object is not strict: even the formal identity fails the
strict left identity law. -/
theorem not_strict (a : FreeBicategory Q) : ¬ Bicategory.Strict (FreeBicategory Q) := by
  intro h
  have e := h.id_comp (𝟙 a)
  simp only [← comp_def, ← id_def] at e
  cases e

end CategoryTheory.FreeBicategory
