/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Order bounds for the Cayley transform `x ↦ (x - 1) / (x + 1)`

In a linearly ordered field, `x ≥ 1` gives `0 ≤ (x - 1) / (x + 1)`
(`TauCeti.sub_one_div_add_one_nonneg`) and `x > -1` gives `(x - 1) / (x + 1) < 1`
(`TauCeti.sub_one_div_add_one_lt_one`); conversely `0 ≤ k < 1` gives `1 ≤ (1 + k) / (1 - k)`
(`TauCeti.one_le_one_add_div_one_sub`). The algebraic inverse identity
`(1 + k) / (1 - k) = x ↔ k = (x - 1) / (x + 1)` is `TauCeti.one_add_div_one_sub_eq_iff`, in
`TauCeti/Algebra/Field/LinearFractional.lean`.

For positive `a` and `b`, `TauCeti.sq_sub_div_add_lt_one` bounds the square of
`(a - b) / (a + b)` by one, regardless of which input is larger.

This is the conversion between a distortion constant `K ≥ 1` of a planar quasiregular map and the
bound `k = (K - 1) / (K + 1) ∈ [0, 1)` on its Beltrami coefficient, with `K = (1 + k) / (1 - k)`.
-/

public section

namespace TauCeti

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {x : α}

/-- For `1 ≤ x`, `(x - 1) / (x + 1)` is nonnegative. -/
theorem sub_one_div_add_one_nonneg (hx : 1 ≤ x) : 0 ≤ (x - 1) / (x + 1) :=
  div_nonneg (by linarith) (by linarith)

/-- For `-1 < x`, `(x - 1) / (x + 1)` is less than `1`. -/
theorem sub_one_div_add_one_lt_one (hx : -1 < x) : (x - 1) / (x + 1) < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

/-- The squared ratio of the difference to the sum of two positive elements is less than one. -/
theorem sq_sub_div_add_lt_one {a b : α} (ha : 0 < a) (hb : 0 < b) :
    ((a - b) / (a + b)) ^ 2 < 1 := by
  rw [div_pow, div_lt_one (pow_pos (add_pos ha hb) 2)]
  nlinarith only [mul_pos ha hb]

/-- For `0 ≤ k < 1`, `(1 + k) / (1 - k)` is at least `1`. -/
theorem one_le_one_add_div_one_sub {k : α} (hk₀ : 0 ≤ k) (hk₁ : k < 1) : 1 ≤ (1 + k) / (1 - k) :=
  (one_le_div (by linarith)).2 (by linarith)

end TauCeti
