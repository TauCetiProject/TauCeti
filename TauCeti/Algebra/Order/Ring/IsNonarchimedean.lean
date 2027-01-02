/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
# Nonarchimedean functions

Mathlib's `IsNonarchimedean f` is the ultrametric inequality `f (a + b) ≤ max (f a) (f b)`. This
file has forms of it for differences, if `f` is invariant under negation
(`IsNonarchimedean.sub_le_max`, `IsNonarchimedean.sub_eq_left_of_lt`), and for finite sums with a
given bound of the terms (`IsNonarchimedean.apply_sum_le_of_forall_le`).
-/

public section

namespace IsNonarchimedean

variable {α R : Type*} [LinearOrder R] {f : α → R}

/-- The ultrametric inequality for a difference. -/
theorem sub_le_max [AddGroup α] (hf : IsNonarchimedean f) (f_neg : ∀ a, f (-a) = f a) (a b : α) :
    f (a - b) ≤ max (f a) (f b) := by
  simpa only [sub_eq_add_neg, f_neg] using hf a (-b)

/-- Subtracting an element with a smaller value does not change the value. -/
theorem sub_eq_left_of_lt [AddGroup α] (hf : IsNonarchimedean f) (f_neg : ∀ a, f (-a) = f a)
    {a b : α} (h : f b < f a) : f (a - b) = f a := by
  rw [sub_eq_add_neg]
  exact hf.add_eq_left_of_lt f_neg (by rwa [f_neg])

/-- The ultrametric inequality for a finite sum: a common bound of the values of the terms, and of
the value at `0`, is a bound of the value of the sum. -/
theorem apply_sum_le_of_forall_le [AddCommMonoid α] (hf : IsNonarchimedean f) {ι : Type*}
    {s : Finset ι} {g : ι → α} {M : R} (h0 : f 0 ≤ M) (h : ∀ i ∈ s, f (g i) ≤ M) :
    f (∑ i ∈ s, g i) ≤ M :=
  Finset.sum_induction g (f · ≤ M) (fun _ _ ha hb ↦ (hf _ _).trans (max_le ha hb)) h0 h

end IsNonarchimedean
