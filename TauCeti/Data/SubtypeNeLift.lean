/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.SubtypeNeLift

/-!
# Composition and scalar multiplication with `Function.subtypeNeLift`

Complements to `Mathlib.Data.SubtypeNeLift`: composing `Function.subtypeNeLift i x a` on the left
with a map `f` (`Function.comp_subtypeNeLift`) and distributing scalar multiplication or vector
addition over `Function.subtypeNeLift` (`Function.smul_subtypeNeLift`,
`Function.vadd_subtypeNeLift`).
-/

public section

namespace Function

/-- Composing `Function.subtypeNeLift i x a` on the left with `f` lifts `f ∘ x` and `f a`. -/
theorem comp_subtypeNeLift {ι α β : Type*} [DecidableEq ι] (f : α → β) (i : ι)
    (x : {j : ι // j ≠ i} → α) (a : α) :
    f ∘ Function.subtypeNeLift i x a = Function.subtypeNeLift i (f ∘ x) (f a) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.subtypeNeLift_of_neq _ _ _ _ h]

/-- Scalar multiplication distributes over `Function.subtypeNeLift`. -/
@[to_additive /-- Vector addition distributes over `Function.subtypeNeLift`. -/]
theorem smul_subtypeNeLift {ι M α : Type*} [DecidableEq ι] [SMul M α] (c : M) (i : ι)
    (x : {j : ι // j ≠ i} → α) (a : α) :
    c • Function.subtypeNeLift i x a = Function.subtypeNeLift i (c • x) (c • a) :=
  comp_subtypeNeLift (c • ·) i x a

end Function
