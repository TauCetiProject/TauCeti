/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Order.SuccPred.WithBot

/-!
# Natural numbers in `WithBot ℤ`

A nonnegative element of `WithBot ℤ` is the image of a natural number, namely of the one obtained by
`WithBot.unbotD` and `Int.toNat`. This converts string functions with values in `ℤ ∪ {−∞}`, such as
those of Kashiwara crystals, into string lengths. The file also has two rules for inequalities
`a + (m + 1) ≤ b` in `ℤ ∪ {−∞}` with a natural number `m`.

## Main results

* `WithBot.coe_toNat_unbotD`: the natural number of a nonnegative element maps to that element.
* `WithBot.eq_natCast_of_forall_lt_natCast_iff`: an element is `r` if it is less than the same
  natural numbers as `r`.
* `WithBot.lt_of_add_natCast_succ_le`: if `a + (m + 1) ≤ b` and `a ≠ ⊥`, then `a < b`.
* `WithBot.add_natCast_succ_le_add_one_iff`: for `b ≠ ⊥`, `a + (m + 1) ≤ b + 1` exactly when
  `a < b + 1` and, if `m ≠ 0`, `a + m ≤ b`.
-/

public section

namespace WithBot

/-- A nonnegative element of `WithBot ℤ` is the image of a natural number. -/
theorem coe_toNat_unbotD {a : WithBot ℤ} (ha : 0 ≤ a) :
    (((a.unbotD 0).toNat : ℤ) : WithBot ℤ) = a := by
  induction a using WithBot.recBotCoe with
  | bot => simp at ha
  | coe n =>
    rw [WithBot.unbotD_coe, Int.toNat_of_nonneg (by exact_mod_cast ha)]

/-- An element of `WithBot ℤ` that is less than the same natural numbers as the natural number `r`
is equal to `r`. -/
theorem eq_natCast_of_forall_lt_natCast_iff {a : WithBot ℤ} {r : ℕ}
    (h : ∀ n : ℕ, a < n ↔ r < n) : a = r := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd ((h 0).1 (bot_lt_iff_ne_bot.2 (WithBot.natCast_ne_bot 0))) r.not_lt_zero
  | coe a =>
    have h1 := h (r + 1)
    have h2 := h r
    norm_cast at h1 h2 ⊢
    omega

/-- If `a + (m + 1) ≤ b` and `a` is finite, then `a < b`. -/
theorem lt_of_add_natCast_succ_le {a b : WithBot ℤ} {m : ℕ} (ha : a ≠ ⊥)
    (h : a + ((m + 1 : ℕ) : WithBot ℤ) ≤ b) : a < b := by
  rw [Nat.cast_succ, add_comm (m : WithBot ℤ), ← add_assoc] at h
  exact (lt_add_one ha).trans_le ((le_add_of_nonneg_right (Nat.cast_nonneg' m)).trans h)

/-- If `b` is finite, then `a + (m + 1) ≤ b + 1` exactly when `a < b + 1` and, if `m ≠ 0`,
`a + m ≤ b`. The first condition is not redundant for `m = 0`, where the second one is empty. -/
theorem add_natCast_succ_le_add_one_iff {a b : WithBot ℤ} {m : ℕ} (hb : b ≠ ⊥) :
    a + ((m + 1 : ℕ) : WithBot ℤ) ≤ b + 1 ↔ a < b + 1 ∧ (m = 0 ∨ a + (m : WithBot ℤ) ≤ b) := by
  rw [Nat.cast_succ, ← add_assoc, WithBot.add_le_add_iff_right one_ne_bot]
  refine ⟨fun h => ⟨?_, Or.inr h⟩, ?_⟩
  · exact ((le_add_of_nonneg_right (Nat.cast_nonneg' m)).trans h).trans_lt (lt_add_one hb)
  · rintro ⟨h, rfl | h'⟩
    · simpa using le_of_lt_add_one h
    · exact h'

end WithBot
