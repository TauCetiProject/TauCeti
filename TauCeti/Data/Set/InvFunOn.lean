/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function

/-!
# Congruence for the inverse of a function on a set

Mathlib's `Function.invFunOn f s b` chooses a solution `a ∈ s` of `f a = b`, or an arbitrary point
if there is none. The choice depends only on the set of solutions.

* `Function.invFunOn_congr`: two equations with the same solutions in `s` have the same chosen
  solution. No injectivity or solvability is needed.
-/

public section

namespace Function

/-- If `f a = b` and `g a = c` are equivalent for `a ∈ s`, then the inverse of `f` on `s` at `b`
equals the inverse of `g` on `s` at `c`. -/
theorem invFunOn_congr {α β γ : Type*} [Nonempty α] {f : α → β} {g : α → γ} {s : Set α} {b : β}
    {c : γ} (h : ∀ a ∈ s, f a = b ↔ g a = c) : invFunOn f s b = invFunOn g s c := by
  have : (fun a ↦ a ∈ s ∧ f a = b) = fun a ↦ a ∈ s ∧ g a = c :=
    funext fun a ↦ propext (and_congr_right (h a))
  classical
  exact congrArg (fun p : α → Prop ↦
    if h : ∃ a, p a then Classical.choose h else Classical.choice ‹Nonempty α›) this

end Function
