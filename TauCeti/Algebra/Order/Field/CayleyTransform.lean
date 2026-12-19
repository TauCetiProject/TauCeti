/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The Cayley transform `x ↦ (x - 1) / (x + 1)`

In a field, the maps `k ↦ (1 + k) / (1 - k)` and `x ↦ (x - 1) / (x + 1)` are mutually inverse
away from `k = 1` and `x = -1`: `(1 + k) / (1 - k) = x` exactly when `k = (x - 1) / (x + 1)`
(`TauCeti.one_add_div_one_sub_eq_iff`). This specialises `TauCeti.moebius_moebius_inv` to the
coefficient matrix `!![1, 1; -1, 1]`, written in the forms `(1 + k) / (1 - k)` and
`(x - 1) / (x + 1)` rather than as `(1 * k + 1) / (-1 * k + 1)`.

In a linearly ordered field, `x ≥ 1` gives `0 ≤ (x - 1) / (x + 1)`
(`TauCeti.sub_one_div_add_one_nonneg`) and `x > -1` gives `(x - 1) / (x + 1) < 1`
(`TauCeti.sub_one_div_add_one_lt_one`).

This is the conversion between a distortion constant `K ≥ 1` of a planar quasiregular map and the
bound `k = (K - 1) / (K + 1) ∈ [0, 1)` on its Beltrami coefficient, with `K = (1 + k) / (1 - k)`.
-/

public section

namespace TauCeti

/-- For `k ≠ 1` and `x ≠ -1`, `(1 + k) / (1 - k) = x` exactly when `k = (x - 1) / (x + 1)`. -/
theorem one_add_div_one_sub_eq_iff {α : Type*} [Field α] {k x : α} (hk : k ≠ 1)
    (hx : x + 1 ≠ 0) : (1 + k) / (1 - k) = x ↔ k = (x - 1) / (x + 1) := by
  rw [div_eq_iff (sub_ne_zero.2 hk.symm), eq_div_iff hx]
  constructor <;> intro h <;> linear_combination h

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {x : α}

/-- For `1 ≤ x`, `(x - 1) / (x + 1)` is nonnegative. -/
theorem sub_one_div_add_one_nonneg (hx : 1 ≤ x) : 0 ≤ (x - 1) / (x + 1) :=
  div_nonneg (by linarith) (by linarith)

/-- For `-1 < x`, `(x - 1) / (x + 1)` is less than `1`. -/
theorem sub_one_div_add_one_lt_one (hx : -1 < x) : (x - 1) / (x + 1) < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

end TauCeti
