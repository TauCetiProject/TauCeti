/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.SuccPred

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

* `WithBot.le_of_lt_add_one`: `c < a + 1 → c ≤ a`.
* `WithBot.lt_add_one`: `a < a + 1` for `a ≠ ⊥`.
* `WithBot.lt_add_one_iff`: `c < a + 1 ↔ c ≤ a` for `a ≠ ⊥`.
-/

public section

namespace WithBot

variable {α : Type*} [LinearOrder α] [Add α] [One α] [SuccAddOrder α]

/-- In `WithBot α`, with `α` a `SuccAddOrder`, `c < a + 1` forces `c ≤ a`. -/
theorem le_of_lt_add_one {a c : WithBot α} (h : c < a + 1) : c ≤ a := by
  induction a with
  | bot => exact absurd h (by simp)
  | coe a =>
    induction c with
    | bot => exact bot_le
    | coe c => exact coe_le_coe.2 (Order.le_of_lt_add_one (by exact_mod_cast h))

/-- In `WithBot α`, with `α` a `SuccAddOrder` without maximal elements, every finite element is
strictly below its successor. -/
theorem lt_add_one [NoMaxOrder α] {a : WithBot α} (ha : a ≠ ⊥) : a < a + 1 := by
  induction a with
  | bot => exact absurd rfl ha
  | coe a => exact_mod_cast Order.lt_add_one_iff.2 le_rfl

/-- In `WithBot α`, with `α` a `SuccAddOrder` without maximal elements, `c < a + 1 ↔ c ≤ a`
whenever `a ≠ ⊥`. -/
protected theorem lt_add_one_iff [NoMaxOrder α] {a c : WithBot α} (ha : a ≠ ⊥) :
    c < a + 1 ↔ c ≤ a :=
  ⟨le_of_lt_add_one, fun h => h.trans_lt (lt_add_one ha)⟩

end WithBot
