/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# The 1-cell opposite of a bicategory

Mathlib's `Bᵒᵖ` reverses the 1-morphisms of a bicategory `B` and keeps the direction of the
2-morphisms. Its 2-morphisms are wrapped in the structure `Bicategory.Opposite.Hom2`. This file
gives the extensionality lemma that reduces an equation in `Bᵒᵖ` to an equation in `B`.

## Main results

* `Bicategory.Opposite.hom2_ext`: 2-morphisms of `Bᵒᵖ` with equal unwrappings are equal.
-/

public section

universe w v u

namespace Bicategory.Opposite

open CategoryTheory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two 2-morphisms of the 1-cell opposite are equal if their unwrappings are equal. -/
@[ext]
theorem hom2_ext {a b : Bᵒᵖ} {f g : a ⟶ b} {x y : f ⟶ g}
    (h : x.unop2 = y.unop2) : x = y :=
  (op2_unop2 x).symm.trans ((congrArg op2 h).trans (op2_unop2 y))

end Bicategory.Opposite
