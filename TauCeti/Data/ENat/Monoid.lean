/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Monoid
import Mathlib.Data.Nat.Cast.Order.Ring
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

An inequality `c x + A ≤ c y + B` between two dimensions `x` and `y`, with natural numbers `c ≠ 0`,
`A` and `B`, is a statement about the natural numbers below `x` and `y`.

## Main results

* `ENat.coe_ne_zero_of_add_one_le`: a successor bound gives a nonzero extended order.
* `ENat.withTop_add_one_le_add_one_iff`: `m + 1 ≤ n + 1 ↔ m ≤ n` in `WithTop ℕ∞`.
* `ENat.WithBot.add_one_le_iff_of_ne_top`: for `a ≠ ⊤` and `b ≠ ⊥` in `WithBot ℕ∞`,
  `a + 1 ≤ b ↔ a < b`.
* `ENat.WithBot.lt_natCast_of_add_one_eq`: if `c + 1 = k` with `k : ℕ`, then `c < k`.
* `ENat.WithBot.le_iff_le_of_add_eq`: if `a + b = N = a' + b'` with `0 ≤ N < ⊤`, then
  `a ≤ a' ↔ b' ≤ b`.
* `ENat.WithBot.add_lt_top_of_lt_top`: `x + y < ⊤` in `WithBot ℕ∞` when `x < ⊤` and `y < ⊤`.
* `ENat.WithBot.natCast_mul_add_natCast_le_iff`: `c * x + A ≤ c * y + B` if and only if for every
  natural number `d ≤ x` there is a natural number `d' ≤ y` with `c * d + A ≤ c * d' + B`.
-/

public section

namespace ENat

/-- An extended order above a successor remains nonzero after adjoining a new top element. -/
theorem coe_ne_zero_of_add_one_le {n r : ℕ∞} (h : n + 1 ≤ r) : (r : WithTop ℕ∞) ≠ 0 := by
  have hr : (0 : ℕ∞) < r := (add_pos_of_right zero_lt_one n).trans_le h
  exact_mod_cast hr.ne'

/-- In `WithTop ℕ∞`, the order of smoothness exponents, one can cancel `+ 1` in an inequality. -/
@[simp]
theorem withTop_add_one_le_add_one_iff {m n : WithTop ℕ∞} : m + 1 ≤ n + 1 ↔ m ≤ n := by
  have h : AddLECancellable (1 : ℕ∞) := fun a b hab ↦
    (ENat.add_le_add_iff_left ENat.one_ne_top).1 hab
  simpa only [WithTop.coe_one] using h.withTop.add_le_add_iff_right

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

/-- The inequality `c * x + A ≤ c * y + B` in `WithBot ℕ∞`, for natural numbers `c ≠ 0`, `A` and
`B`, in terms of the natural numbers below `x` and `y`. If `y = ⊥`, it says that `x = ⊥`. -/
theorem natCast_mul_add_natCast_le_iff {c : ℕ} (hc : c ≠ 0) {x y : WithBot ℕ∞} {A B : ℕ} :
    c * x + A ≤ c * y + B ↔ ∀ d : ℕ, (d : WithBot ℕ∞) ≤ x →
      ∃ d' : ℕ, (d' : WithBot ℕ∞) ≤ y ∧ c * d + A ≤ c * d' + B := by
  have hnat (d d' : ℕ) : c * (d : WithBot ℕ∞) + A ≤ c * (d' : WithBot ℕ∞) + B ↔
      c * d + A ≤ c * d' + B := by norm_cast
  have hc₀ : (0 : WithBot ℕ∞) ≤ c := Nat.cast_nonneg c
  have hle (m : ℕ) : m ≤ c * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hc)
  refine ⟨fun h d hd ↦ ?_, fun h ↦ ?_⟩
  · have hdy : c * (d : WithBot ℕ∞) + A ≤ c * y + B := (by gcongr : _ ≤ c * x + A).trans h
    induction y with
    | bot =>
      rw [WithBot.mul_bot (by exact_mod_cast hc), WithBot.bot_add, le_bot_iff] at hdy
      exact absurd hdy (by norm_cast)
    | coe y =>
      induction y using ENat.recTopCoe with
      | top => exact ⟨d + A, by norm_cast; exact le_top, by have := hle A; rw [mul_add]; omega⟩
      | coe d' => exact ⟨d', le_rfl, (hnat d d').1 hdy⟩
  · induction x with
    | bot => simp [WithBot.mul_bot, hc]
    | coe x =>
      induction x using ENat.recTopCoe with
      | top =>
        have hy : y = ⊤ := eq_top_iff_forall_ge.2 fun m ↦ by
          obtain ⟨d', hd', h'⟩ := h (m + B) le_top
          refine (Nat.cast_le.2 (Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hc))).trans hd'
          have := hle B
          rw [mul_add] at h'
          omega
        subst hy
        have htop : (c : ℕ∞) * ⊤ + B = ⊤ := by
          rw [ENat.mul_top (by exact_mod_cast hc), top_add]
        rw [← WithBot.coe_top]
        exact le_top.trans_eq (by exact_mod_cast htop.symm)
      | coe d =>
        obtain ⟨d', hd', h'⟩ := h d le_rfl
        exact ((hnat d d').2 h').trans (by gcongr)

end ENat.WithBot
