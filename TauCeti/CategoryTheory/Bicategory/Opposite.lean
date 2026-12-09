/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# Extensionality for 2-morphisms in the 1-cell opposite bicategory

Provides the `@[ext]` lemma `CategoryTheory.Bicategory.Opposite.hom₂_ext` for 2-morphisms in
Mathlib's 1-cell opposite bicategory `Bᵒᵖ`.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), 75–103: duality of 2-categories.
-/

public section

universe w v u

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Bicategory.Opposite

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two 2-morphisms in `Bᵒᵖ` are equal when their underlying 2-morphisms in `B` are equal. -/
@[ext]
theorem hom₂_ext {a b : Bᵒᵖ} {f g : a ⟶ b} {η θ : f ⟶ g} (h : η.unop2 = θ.unop2) : η = θ := by
  cases η
  cases θ
  exact congrArg _ h

end CategoryTheory.Bicategory.Opposite
