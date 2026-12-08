/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The bounded transform `t ↦ t / (1 + t)`

On the nonnegative elements of a linearly ordered field, `t ↦ t / (1 + t)` is monotone,
subadditive and bounded by `1`, and it is comparable to `min 1 t` up to a factor `2`:
`min 1 t / 2 ≤ t / (1 + t) ≤ min 1 t`. These are exactly the properties that make
`(x, y) ↦ d(x, y) / (1 + d(x, y))` a bounded pseudometric with the same small distances as `d`,
which is how countably many sup-distances on compact sets are combined into one metric for
compact convergence.

## Main results

* `TauCeti.div_one_add_le_div_one_add_iff`: monotonicity on nonnegative elements, in both
  directions.
* `TauCeti.add_div_one_add_le`: subadditivity
  `(a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b)`.
* `TauCeti.div_one_add_lt_one`, `TauCeti.div_one_add_le_self`: the bounds by `1` and by `t`.
* `TauCeti.div_one_add_le_min_one`, `TauCeti.min_one_div_two_le_div_one_add`: the comparison with
  `min 1 t`.
-/

public section

namespace TauCeti

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {a b : α}

/-- On nonnegative elements, `t ↦ t / (1 + t)` is monotone and reflects the order. -/
theorem div_one_add_le_div_one_add_iff (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (1 + a) ≤ b / (1 + b) ↔ a ≤ b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- On nonnegative elements, `t ↦ t / (1 + t)` is strictly monotone. -/
theorem div_one_add_lt_div_one_add_iff (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (1 + a) < b / (1 + b) ↔ a < b := by
  simp only [← not_le, div_one_add_le_div_one_add_iff hb ha]

/-- For `0 ≤ t`, `t / (1 + t) < 1`. -/
theorem div_one_add_lt_one (ha : 0 ≤ a) : a / (1 + a) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

/-- For `0 ≤ t`, `t / (1 + t) ≤ t`. -/
theorem div_one_add_le_self (ha : 0 ≤ a) : a / (1 + a) ≤ a :=
  div_le_self ha (by linarith)

/-- Subadditivity of `t ↦ t / (1 + t)` on nonnegative elements. -/
theorem add_div_one_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]

/-- For `0 ≤ t`, `t / (1 + t) ≤ min 1 t`. -/
theorem div_one_add_le_min_one (ha : 0 ≤ a) : a / (1 + a) ≤ min 1 a :=
  le_min (div_one_add_lt_one ha).le (div_one_add_le_self ha)

/-- For `0 ≤ t`, `min 1 t / 2 ≤ t / (1 + t)`. -/
theorem min_one_div_two_le_div_one_add (ha : 0 ≤ a) : min 1 a / 2 ≤ a / (1 + a) := by
  rw [div_le_div_iff₀ two_pos (by positivity)]
  rcases le_total a 1 with h | h
  · rw [min_eq_right h]
    nlinarith
  · rw [min_eq_left h]
    linarith

end TauCeti
