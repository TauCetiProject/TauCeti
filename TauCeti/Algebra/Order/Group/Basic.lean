/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# Integer powers in ordered abelian groups

This file complements `Mathlib.Algebra.Order.Group.Basic`. In an ordered abelian group, written
multiplicatively, an inequality `x * b ^ k ≤ 1` can be raised to a nonzero integer power `m`. This
turns finitely many inequalities in one unknown `b` into bounds for a single power of `b`.

## Main results

* `TauCeti.mul_zpow_le_one_iff_of_pos` and `TauCeti.mul_zpow_le_one_iff_of_neg`: in any ordered
  abelian group, `x * b ^ k ≤ 1` is equivalent to a bound of `b ^ (k * m)` by `x ^ (-m)`, from
  above for `m > 0` and from below for `m < 0`.
-/

public section

namespace TauCeti

/-- Raising the inequality `x * b ^ k ≤ 1` to a positive power `m` gives an upper bound for
`b ^ (k * m)`. -/
@[to_additive /-- Multiplying the inequality `x + k • b ≤ 0` by a positive integer `m` gives
an upper bound for `(k * m) • b`. -/]
theorem mul_zpow_le_one_iff_of_pos {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (x b : Γ) (k : ℤ) {m : ℤ} (hm : 0 < m) : x * b ^ k ≤ 1 ↔ b ^ (k * m) ≤ x ^ (-m) := by
  rw [zpow_mul, zpow_neg, ← inv_zpow, zpow_le_zpow_iff_left hm, mul_comm,
    le_inv_iff_mul_le_one_right]

/-- Raising the inequality `x * b ^ k ≤ 1` to a negative power `m` gives a lower bound for
`b ^ (k * m)`. -/
@[to_additive /-- Multiplying the inequality `x + k • b ≤ 0` by a negative integer `m` gives
a lower bound for `(k * m) • b`. -/]
theorem mul_zpow_le_one_iff_of_neg {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    (x b : Γ) (k : ℤ) {m : ℤ} (hm : m < 0) : x * b ^ k ≤ 1 ↔ x ^ (-m) ≤ b ^ (k * m) := by
  rw [mul_zpow_le_one_iff_of_pos x b k (neg_pos.2 hm), Int.mul_neg, zpow_neg, zpow_neg x (-m),
    inv_le_inv_iff]

end TauCeti
