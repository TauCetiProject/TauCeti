/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.SubtypeNeLift

/-!
# Composition, scalar multiplication, and zero-extension with `Function.subtypeNeLift`

Complements to `Mathlib.Data.SubtypeNeLift`: composing `Function.subtypeNeLift i x a` on the left
with a map `f` (`Function.comp_subtypeNeLift`), distributing scalar multiplication or vector
addition over `Function.subtypeNeLift` (`Function.smul_subtypeNeLift`,
`Function.vadd_subtypeNeLift`), and identifying `Function.subtypeNeLift i 0 a` with `Pi.single i a`
(`Function.subtypeNeLift_zero`).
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

/-- Extending the zero function on `{j // j ≠ i}` by `a` at `i` gives `Pi.single i a`. -/
@[simp]
theorem subtypeNeLift_zero {ι : Type*} {M : ι → Type*} [DecidableEq ι] [∀ j, Zero (M j)]
    (i : ι) (a : M i) :
    Function.subtypeNeLift i (0 : ∀ j : {j : ι // j ≠ i}, M j) a = Pi.single i a := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.subtypeNeLift_of_neq _ _ _ _ h, Pi.single_eq_of_ne h]

end Function
