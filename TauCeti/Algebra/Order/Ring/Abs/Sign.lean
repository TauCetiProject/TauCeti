/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Cast.Basic

/-!
# Elements with a given absolute value and integer signs

In a ring with a linear order, an element `x` with `|x| = c` is `ε c` for an integer sign `ε = ±1`.

## Main results

* `TauCeti.exists_eq_intCast_mul_of_abs_eq`: if `|x| = c`, then `x = ε * c` with `ε = ±1`.
-/

public section

/-- An element `x` with `|x| = c` is `ε * c` for an integer sign `ε = ±1`. -/
theorem TauCeti.exists_eq_intCast_mul_of_abs_eq {R : Type*} [Ring R] [LinearOrder R] {x c : R}
    (h : |x| = c) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * c := by
  rcases eq_or_eq_neg_of_abs_eq h with h | h
  · exact ⟨1, .inl rfl, by rw [h, Int.cast_one, one_mul]⟩
  · exact ⟨-1, .inr rfl, by rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]⟩
