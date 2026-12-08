/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Free
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.Combinatorics.Quiver.SingleObj

/-!
# Non-strictness of free bicategories

The 1-cells of a free bicategory retain their formal parentheses. Three generating arrows
have unequal left- and right-associated composites, although the associator gives an
isomorphism between them. In particular, the free bicategory on one loop supplies a
concrete obstruction to using a bicategory's given 1-cell composition as ordinary category
composition. Even its formal identity does not satisfy the strict left identity law.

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

/-- Formal composites of three generators retain their different parentheses. -/
theorem of_map_comp_assoc_ne {a b c d : Q} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} :
    (of.map f ≫ of.map g) ≫ of.map h ≠ of.map f ≫ (of.map g ≫ of.map h) := by
  intro e
  cases e

/-- A free bicategory with an object is not strict: even the formal identity fails the
strict left identity law. -/
theorem not_strict (a : FreeBicategory Q) : ¬ Bicategory.Strict (FreeBicategory Q) := by
  intro h
  have e := h.id_comp (𝟙 a)
  cases e

end CategoryTheory.FreeBicategory

namespace TauCeti

open CategoryTheory CategoryTheory.Bicategory

/-- In the free bicategory on one loop, a nonidentity generating loop has distinct triple
composites joined by the associator isomorphism. -/
theorem exists_nonassociative_free_loop :
    ∃ (a : FreeBicategory (Quiver.SingleObj Unit)) (f : a ⟶ a),
      f ≠ 𝟙 a ∧ (f ≫ f) ≫ f ≠ f ≫ (f ≫ f) ∧
        Nonempty (((f ≫ f) ≫ f) ≅ (f ≫ (f ≫ f))) := by
  refine ⟨Quiver.SingleObj.star Unit, FreeBicategory.Hom.of (), ?_,
    FreeBicategory.of_map_comp_assoc_ne, ⟨α_ _ _ _⟩⟩
  intro e
  cases e

end TauCeti
