/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Equiv.Basic

/-!
# Equality of functions on and off a pair of points

Two functions are equal when they agree at two points `a` and `b` and away from `{a, b}`. This file
states this for `f = g` and for `f = g ∘ Equiv.swap a b`. In this form it computes the matrix
entries of operators which act on two coordinates of a tuple, where the agreement away from `{a, b}`
is a common condition.

## Main results

* `Function.eq_iff_forall_notMem_pair`: `f = g` in terms of the values off and on `{a, b}`.
* `Function.eq_comp_swap_iff_forall_notMem_pair`: the same for `f = g ∘ Equiv.swap a b`.
-/

public section

namespace Function

variable {α : Type*} [DecidableEq α]

/-- Two functions are equal exactly when they agree away from `{a, b}`, at `a` and at `b`. -/
theorem eq_iff_forall_notMem_pair {β : α → Sort*} {f g : ∀ x, β x} (a b : α) :
    f = g ↔ (∀ x ∉ ({a, b} : Finset α), f x = g x) ∧ f a = g a ∧ f b = g b := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ funext fun x ↦ ?_⟩
  grind

/-- A function `f` is `g` with the values at `a` and `b` exchanged exactly when `f` and `g` agree
away from `{a, b}`, and `f a = g b` and `f b = g a`. -/
theorem eq_comp_swap_iff_forall_notMem_pair {β : Sort*} {f g : α → β} (a b : α) :
    f = g ∘ Equiv.swap a b ↔
      (∀ x ∉ ({a, b} : Finset α), f x = g x) ∧ f a = g b ∧ f b = g a := by
  rw [eq_iff_forall_notMem_pair a b]
  refine and_congr (forall₂_congr fun x hx ↦ ?_) (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rw [comp_apply, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]

end Function
