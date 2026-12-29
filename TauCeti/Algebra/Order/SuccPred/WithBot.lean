/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Adding one in `WithBot α`

Let `α` be a linear order in which the successor is `x ↦ x + 1` (`SuccAddOrder`), such as `ℤ`.
Adjoining a bottom element `⊥` with `⊥ + 1 = ⊥`, the successor description survives in the form
`c < a + 1 → c ≤ a`, and every finite element is still strictly below its successor. Neither
`WithBot α` nor `WithBot ℤ` is a `SuccAddOrder`, so Mathlib's `Order.le_of_lt_add_one` does not
apply directly.

These facts are used for string functions with values in `ℤ ∪ {−∞}`, such as those of Kashiwara
crystals.

## Main results

* `WithBot.add_one_le_of_lt`: `a < c → a + 1 ≤ c`.
* `WithBot.le_of_lt_add_one`: `c < a + 1 → c ≤ a`.
* `WithBot.lt_add_one`: `a < a + 1` for `a ≠ ⊥`.
* `WithBot.nsmul_add_natCast_le_nsmul_of_lt`: `a < c → n • a + n ≤ n • c`.
-/

public section

namespace WithBot

/-- In `WithBot α`, with `α` a preorder and a `SuccAddOrder`, `a < c` implies `a + 1 ≤ c`. -/
theorem add_one_le_of_lt {α : Type*} [Preorder α] [Add α] [One α] [SuccAddOrder α]
    {a c : WithBot α} (h : a < c) : a + 1 ≤ c := by
  induction a with
  | bot => simp
  | coe a =>
    induction c with
    | bot => exact absurd h not_lt_bot
    | coe c => exact_mod_cast Order.add_one_le_of_lt (coe_lt_coe.1 h)

variable {α : Type*} [LinearOrder α] [Add α] [One α] [SuccAddOrder α]

/-- In `WithBot α`, with `α` a `SuccAddOrder`, `c < a + 1` forces `c ≤ a`. -/
theorem le_of_lt_add_one {a c : WithBot α} (h : c < a + 1) : c ≤ a :=
  not_lt.1 fun hac => (add_one_le_of_lt hac).not_gt h

/-- In `WithBot α`, with `α` a `SuccAddOrder` without maximal elements, every finite element is
strictly below its successor. -/
theorem lt_add_one [NoMaxOrder α] {a : WithBot α} (ha : a ≠ ⊥) : a < a + 1 := by
  induction a with
  | bot => exact absurd rfl ha
  | coe a => exact_mod_cast Order.lt_add_one_iff.2 le_rfl

/-- In `WithBot α`, with `α` a preordered commutative additive monoid with one and a
`SuccAddOrder`, `a < c` implies `n • a + n ≤ n • c`. -/
theorem nsmul_add_natCast_le_nsmul_of_lt {α : Type*} [AddCommMonoidWithOne α] [Preorder α]
    [IsOrderedAddMonoid α] [SuccAddOrder α] {a c : WithBot α} (h : a < c) (n : ℕ) :
    n • a + (n : WithBot α) ≤ n • c := by
  rw [← nsmul_one, ← nsmul_add]
  exact nsmul_le_nsmul_right (add_one_le_of_lt h) n

end WithBot
