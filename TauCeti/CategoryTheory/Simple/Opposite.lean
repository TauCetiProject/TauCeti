/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Simple

/-!
# Simple objects in the opposite category

An object of an abelian category `C` is simple if and only if its opposite is simple in `Cᵒᵖ`: in an
abelian category, the simple objects are also the objects `X` such that every epimorphism out of `X`
is either an isomorphism or zero.

## Main results

* `CategoryTheory.simple_op_iff`, `CategoryTheory.simple_unop_iff`: simplicity is self-dual in an
  abelian category.
-/

public section

open Opposite CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

/-- An object of an abelian category is simple if and only if its opposite is simple. -/
@[simp]
theorem simple_op_iff {X : C} : Simple (op X) ↔ Simple X := by
  refine ⟨fun _ => simple_of_cosimple X fun f _ => ?_, fun _ => ⟨fun f _ => ?_⟩⟩
  · rw [← isIso_op_iff, Simple.mono_isIso_iff_nonzero f.op, ne_eq, ne_eq,
      ← op_zero, Quiver.Hom.op_inj.eq_iff]
  · rw [← isIso_unop_iff, ne_eq, ← Quiver.Hom.unop_inj.eq_iff, unop_zero]
    refine ⟨fun _ h => Simple.not_isZero X (.of_mono_eq_zero f.unop h), isIso_of_epi_of_ne_zero⟩

/-- An object of the opposite of an abelian category is simple if and only if the underlying object
is simple. -/
@[simp]
theorem simple_unop_iff {X : Cᵒᵖ} : Simple X.unop ↔ Simple X :=
  simple_op_iff.symm

/-- The opposite of a simple object of an abelian category is simple. -/
instance simple_op (X : C) [Simple X] : Simple (op X) :=
  simple_op_iff.mpr ‹_›

/-- The object underlying a simple object of the opposite of an abelian category is simple. -/
instance simple_unop (X : Cᵒᵖ) [Simple X] : Simple X.unop :=
  simple_unop_iff.mpr ‹_›

end CategoryTheory
