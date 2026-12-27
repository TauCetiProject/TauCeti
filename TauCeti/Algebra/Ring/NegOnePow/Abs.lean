/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.NegOnePow
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Multiplication by signs and absolute values

Multiplication by the sign `(-1) ^ n`, the image of `Int.negOnePow n` in a ring, is an involution.
In a ring with a lattice order it preserves absolute values. Conversely, an element `x` of a ring
with a linear order such that `|x| = c` is `ε c` for an integer sign `ε = ±1`.

## Main results

* `Int.negOnePow_mul_negOnePow_mul`: `(-1) ^ n * ((-1) ^ n * x) = x`.
* `Int.abs_negOnePow_mul`: `|(-1) ^ n * x| = |x|`.
* `TauCeti.exists_eq_intCast_mul_of_abs_eq`: if `|x| = c`, then `x = ε * c` with `ε = ±1`.
-/

public section

variable {R : Type*} [Ring R]

/-- Multiplying twice by the sign `(-1) ^ n` in a ring gives back the element. -/
theorem Int.negOnePow_mul_negOnePow_mul (n : ℤ) (x : R) :
    ((n.negOnePow : ℤ) : R) * (((n.negOnePow : ℤ) : R) * x) = x := by
  rw [← mul_assoc, ← TauCeti.negOnePowCast_eq_intCast, TauCeti.negOnePowCast_mul_self, one_mul]

/-- Multiplication by the sign `(-1) ^ n` preserves absolute values. -/
theorem Int.abs_negOnePow_mul [Lattice R] (n : ℤ) (x : R) :
    |((n.negOnePow : ℤ) : R) * x| = |x| := by
  rcases Int.units_eq_one_or n.negOnePow with h | h <;> simp [h]

/-- An element `x` with `|x| = c` is `ε * c` for an integer sign `ε = ±1`. -/
theorem TauCeti.exists_eq_intCast_mul_of_abs_eq [LinearOrder R] {x c : R} (h : |x| = c) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * c := by
  rcases eq_or_eq_neg_of_abs_eq h with h | h
  · exact ⟨1, .inl rfl, by rw [h, Int.cast_one, one_mul]⟩
  · exact ⟨-1, .inr rfl, by rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]⟩
