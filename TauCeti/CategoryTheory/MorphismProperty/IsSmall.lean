/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.IsSmall

/-!
# Small families of morphisms

Small families of arrows in a category are closed under binary unions.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

/-- A union of two small families of arrows is small. -/
instance isSmall_sup {C : Type u} [Category.{v} C] (P Q : MorphismProperty C)
    [IsSmall.{w} P] [IsSmall.{w} Q] : IsSmall.{w} (P ⊔ Q) := by
  rw [sup_eq_iSup]
  have (b : Bool) : IsSmall.{w} (bif b then P else Q) := by
    cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> infer_instance
  infer_instance

end CategoryTheory.MorphismProperty
