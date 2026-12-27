/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Monoid
import Mathlib.Order.SuccPred.ENat

/-!
# Successor bounds and cancellation in extended natural numbers

Krull dimensions take values in `WithBot ℕ∞`, and a dimension formula often has the shape
`c + 1 = k` for a natural number `k`. In `WithBot ℕ∞` the inequality `c < c + 1` fails for
`c = ⊥` and `c = ⊤`, but a successor equal to a natural number rules both cases out, so `c < k`.

Away from `a = ⊤` and `b = ⊥`, the bounds `a + 1 ≤ b` and `a < b` are equivalent in
`WithBot ℕ∞`, which turns an additive dimension bound into a strict one.

A successor bound in `ℕ∞` also gives a nonzero order after coercion to `WithTop ℕ∞`.

Two dimension formulas `a + b = N` and `a' + b' = N` with the same finite nonnegative total can
be compared: the first summands compare in the opposite direction to the second summands.
Additive cancellation fails in `WithBot ℕ∞` in general, because of `⊥` and `⊤`.

## Main results

* `ENat.coe_ne_zero_of_add_one_le`: a successor bound gives a nonzero extended order.
* `ENat.WithBot.add_one_le_iff_of_ne_top`: for `a ≠ ⊤` and `b ≠ ⊥` in `WithBot ℕ∞`,
  `a + 1 ≤ b ↔ a < b`.
* `ENat.WithBot.lt_natCast_of_add_one_eq`: if `c + 1 = k` with `k : ℕ`, then `c < k`.
* `ENat.WithBot.le_iff_le_of_add_eq`: if `a + b = N = a' + b'` with `0 ≤ N < ⊤`, then
  `a ≤ a' ↔ b' ≤ b`.
* `ENat.WithBot.add_lt_top_of_lt_top`: `x + y < ⊤` in `WithBot ℕ∞` when `x < ⊤` and `y < ⊤`.
-/

public section

namespace ENat

/-- An extended order above a successor remains nonzero after adjoining a new top element. -/
theorem coe_ne_zero_of_add_one_le {n r : ℕ∞} (h : n + 1 ≤ r) : (r : WithTop ℕ∞) ≠ 0 := by
  have hr : (0 : ℕ∞) < r := (add_pos_of_right zero_lt_one n).trans_le h
  exact_mod_cast hr.ne'

end ENat

namespace ENat.WithBot

/-- In `WithBot ℕ∞`, for `a ≠ ⊤` and `b ≠ ⊥`, the successor bound `a + 1 ≤ b` is equivalent to
`a < b`. -/
theorem add_one_le_iff_of_ne_top {a b : WithBot ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊥) :
    a + 1 ≤ b ↔ a < b := by
  cases a with
  | bot => simp [bot_lt_iff_ne_bot, hb]
  | coe a =>
    cases b with
    | bot => exact absurd rfl hb
    | coe b =>
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_lt_coe]
      exact ENat.add_one_le_iff (by simpa [← WithBot.coe_top] using ha)

/-- In `WithBot ℕ∞`, an element whose successor is a natural number is smaller than it. -/
theorem lt_natCast_of_add_one_eq {c : WithBot ℕ∞} {k : ℕ} (h : c + 1 = k) : c < k :=
  (le_add_of_nonneg_right zero_le_one).trans_eq h |>.lt_of_ne (by rintro rfl; norm_cast at h; omega)

/-- Comparison in `WithBot ℕ∞`: if `a + b = N = a' + b'` with `N` finite and nonnegative, then
`a ≤ a'` exactly when `b' ≤ b`. -/
theorem le_iff_le_of_add_eq {a b a' b' N : WithBot ℕ∞} (h : a + b = N) (h' : a' + b' = N)
    (hbot : 0 ≤ N) (htop : N < ⊤) : a ≤ a' ↔ b' ≤ b := by
  lift N to ℕ∞ using ((WithBot.bot_lt_coe 0).trans_le hbot).ne'
  lift N to ℕ using (WithBot.coe_lt_coe.1 htop).ne
  obtain ⟨a, b, rfl, rfl, hN⟩ := WithBot.add_eq_coe.1 h
  obtain ⟨a', b', rfl, rfl, hN'⟩ := WithBot.add_eq_coe.1 h'
  have hab : a + b ≠ ⊤ := hN ▸ natCast_ne_top N
  have hab' : a' + b' ≠ ⊤ := hN' ▸ natCast_ne_top N
  simp only [ne_eq, add_eq_top, not_or] at hab hab'
  lift a to ℕ using hab.1
  lift b to ℕ using hab.2
  lift a' to ℕ using hab'.1
  lift b' to ℕ using hab'.2
  norm_cast at hN hN' ⊢
  omega

/-- Addition in `WithBot ℕ∞` stays strictly below `⊤` when both summands are below `⊤`.
The converse fails because `⊥ + ⊤ = ⊥ < ⊤`. -/
theorem add_lt_top_of_lt_top {x y : WithBot ℕ∞} (hx : x < ⊤) (hy : y < ⊤) : x + y < ⊤ := by
  cases x with
  | bot => simp [← WithBot.coe_top]
  | coe x =>
    cases y with
    | bot => simp [← WithBot.coe_top]
    | coe y =>
      simp only [← WithBot.coe_add, ← WithBot.coe_top, WithBot.coe_lt_coe,
        ENat.add_lt_top] at hx hy ⊢
      exact ⟨hx, hy⟩

end ENat.WithBot
