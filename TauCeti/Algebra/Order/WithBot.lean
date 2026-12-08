/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.SuccPred

/-!
# Successor bounds and additive-group translations in `WithBot`

This file provides `WithBot` versions of successor-order bounds (`x < y + 1` vs `x ≤ y`) and
equivalences for moving a finite additive-group element across an inequality (`a + (-k) ≤ b ↔
a ≤ b + k` and its strict / right-hand counterparts).

## Main results

* `WithBot.le_of_lt_add_one`: `a < b + 1 → a ≤ b`.
* `WithBot.lt_add_one_iff`: `a < b + 1 ↔ a ≤ b` when `b ≠ ⊥`.
* `WithBot.add_neg_le_iff_le_add`: `a + (-k : G) ≤ b ↔ a ≤ b + k`.
* `WithBot.le_add_neg_iff_add_le`: `a ≤ b + (-k : G) ↔ a + k ≤ b`.
* `WithBot.add_neg_lt_iff_lt_add`: `a + (-k : G) < b ↔ a < b + k`.
* `WithBot.lt_add_neg_iff_add_lt`: `a < b + (-k : G) ↔ a + k < b`.
-/

public section

namespace WithBot

/-- In a `SuccAddOrder` with a linear order, `a < b + 1` in `WithBot α` implies `a ≤ b`. -/
protected theorem le_of_lt_add_one {α : Type*} [LinearOrder α] [Add α] [One α] [SuccAddOrder α]
    {a b : WithBot α} (h : a < b + 1) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | coe x =>
    cases b with
    | bot => simp at h
    | coe y =>
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe] at h
      exact WithBot.coe_le_coe.mpr (Order.le_of_lt_add_one h)

/-- In a `SuccAddOrder` without maximal elements, `a < b + 1 ↔ a ≤ b` in `WithBot α` whenever
`b ≠ ⊥`. -/
protected theorem lt_add_one_iff {α : Type*} [LinearOrder α] [Add α] [One α] [SuccAddOrder α]
    [NoMaxOrder α] {a b : WithBot α} (hb : b ≠ ⊥) : a < b + 1 ↔ a ≤ b := by
  cases b with
  | bot => exact absurd rfl hb
  | coe y =>
    cases a with
    | bot => simp [← WithBot.coe_one, ← WithBot.coe_add]
    | coe x =>
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe, WithBot.coe_le_coe,
        Order.lt_add_one_iff]

/-- Translating a non-strict inequality in `WithBot G` by a finite `k : G` on the left. -/
protected theorem add_neg_le_iff_le_add {G : Type*} [AddGroup G] [LE G] [AddRightMono G]
    {a b : WithBot G} {k : G} :
    a + ((-k : G) : WithBot G) ≤ b ↔ a ≤ b + (k : WithBot G) := by
  rw [← WithBot.add_le_add_iff_right (z := (k : WithBot G)) WithBot.coe_ne_bot,
    add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

/-- Translating a non-strict inequality in `WithBot G` by a finite `k : G` on the right. -/
protected theorem le_add_neg_iff_add_le {G : Type*} [AddGroup G] [LE G] [AddRightMono G]
    {a b : WithBot G} {k : G} :
    a ≤ b + ((-k : G) : WithBot G) ↔ a + (k : WithBot G) ≤ b := by
  rw [← WithBot.add_le_add_iff_right (z := (k : WithBot G)) WithBot.coe_ne_bot,
    add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

/-- Translating a strict inequality in `WithBot G` by a finite `k : G` on the left. -/
protected theorem add_neg_lt_iff_lt_add {G : Type*} [AddGroup G] [LT G] [AddRightStrictMono G]
    {a b : WithBot G} {k : G} :
    a + ((-k : G) : WithBot G) < b ↔ a < b + (k : WithBot G) := by
  rw [← WithBot.add_lt_add_iff_right (z := (k : WithBot G)) WithBot.coe_ne_bot,
    add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

/-- Translating a strict inequality in `WithBot G` by a finite `k : G` on the right. -/
protected theorem lt_add_neg_iff_add_lt {G : Type*} [AddGroup G] [LT G] [AddRightStrictMono G]
    {a b : WithBot G} {k : G} :
    a < b + ((-k : G) : WithBot G) ↔ a + (k : WithBot G) < b := by
  rw [← WithBot.add_lt_add_iff_right (z := (k : WithBot G)) WithBot.coe_ne_bot,
    add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

end WithBot
