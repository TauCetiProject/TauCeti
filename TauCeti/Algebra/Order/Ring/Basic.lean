/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith

/-!
# Inequalities in ordered rings

For `0 ≤ c` and `1 ≤ p` in a linearly ordered commutative ring, a lower bound `-c < a * p` gives
`-c < a`, since multiplying a negative `a` by `p ≥ 1` only decreases it. With `c` the dimension
of the space, this is the exponent step showing that a power `‖x‖ ^ a` which is locally `Lᵖ` is
also locally integrable.

In an ordered semiring, for `s, t ≥ 0` and `i + j ≤ M`, the product `(1 + s) ^ i (1 + t) ^ j` is
at most `(1 + s + t) ^ M`. This combines polynomial weights in two variables into one, as in
decay estimates in `1 + ‖ξ‖ + ‖m‖`. Also `(n : α) * b` is nonnegative as soon as `0 < n → 0 ≤ b`
(`TauCeti.natCast_mul_nonneg`).

In an ordered semiring, `(1 + a) ^ n + a ≤ 1 + 2 ^ n a` for `0 ≤ a ≤ 1`. With subtraction this
reads `(1 + a) ^ n ≤ 1 + (2 ^ n - 1) a`; over the reals the right side is the chord of
`a ↦ (1 + a) ^ n` over `[0, 1]`, where that function is convex. This is the upper counterpart of
Bernoulli's inequality `1 + n a ≤ (1 + a) ^ n`.

In a cancellative ordered semiring with additive differences, a deficit inequality
`M * Q + c * x ≤ M * P` with `Q ≤ P`, `M ≤ c * P`, and `0 < c` upgrades to `P * Q + x ≤ P ^ 2`,
replacing the factor `M` by `c * P` and cancelling `c`.

In a linearly ordered semiring, clipping two nonnegative elements `x`, `y` at `1` preserves a
lower bound `1 ≤ a x + y` when `a = 0` or `1 ≤ a`. This caps a dual certificate of a covering
linear programme at `1` without losing feasibility.

## Main results

* `TauCeti.neg_lt_of_neg_lt_mul`: `-c < a` from `-c < a * p` for `0 ≤ c` and `1 ≤ p`.
* `TauCeti.one_add_pow_mul_one_add_pow_le`: `(1 + s) ^ i (1 + t) ^ j ≤ (1 + s + t) ^ M` for
  `s, t ≥ 0` and `i + j ≤ M`.
* `TauCeti.one_add_pow_add_le_one_add_two_pow_mul`: `(1 + a) ^ n + a ≤ 1 + 2 ^ n a` for
  `0 ≤ a ≤ 1`.
* `TauCeti.natCast_mul_nonneg`: `0 ≤ (n : α) * b` when `0 < n → 0 ≤ b`.
* `TauCeti.mul_add_le_sq_of_mul_add_le_mul`: `P * Q + x ≤ P ^ 2` from `0 < c`, `Q ≤ P`,
  `M ≤ c * P`, and `M * Q + c * x ≤ M * P`.
* `TauCeti.le_mul_min_add_min`: `c ≤ a min(x, c) + min(y, c)` from `c ≤ a x + y` for
  `c, x, y ≥ 0` and `a = 0 ∨ 1 ≤ a`.
-/

public section

namespace TauCeti

/-- For `c ≥ 0` and `p ≥ 1`, the condition `a p > -c` implies `a > -c`, since multiplying a
negative `a` by `p` only decreases it. With `c` the dimension of the space: when `‖x‖ ^ a` is
locally `Lᵖ`, it is also locally integrable. -/
theorem neg_lt_of_neg_lt_mul {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {a p c : α} (hc : 0 ≤ c) (hp : 1 ≤ p) (h : -c < a * p) : -c < a := by
  nlinarith

/-- `(1 + s) ^ i (1 + t) ^ j ≤ (1 + s + t) ^ M` for `s, t ≥ 0` and `i + j ≤ M`. -/
theorem one_add_pow_mul_one_add_pow_le {α : Type*} [Semiring α] [PartialOrder α]
    [IsOrderedRing α] {s t : α} (hs : 0 ≤ s) (ht : 0 ≤ t) {i j M : ℕ} (h : i + j ≤ M) :
    (1 + s) ^ i * (1 + t) ^ j ≤ (1 + s + t) ^ M := by
  have hs' : 0 ≤ 1 + s := add_nonneg zero_le_one hs
  have ht' : 0 ≤ 1 + t := add_nonneg zero_le_one ht
  have hst : 1 + t ≤ 1 + s + t := by rw [add_right_comm]; exact le_add_of_nonneg_right hs
  calc (1 + s) ^ i * (1 + t) ^ j ≤ (1 + s + t) ^ i * (1 + s + t) ^ j :=
        mul_le_mul (pow_le_pow_left₀ hs' (le_add_of_nonneg_right ht) i)
          (pow_le_pow_left₀ ht' hst j) (pow_nonneg ht' j) (pow_nonneg (ht'.trans hst) i)
    _ = (1 + s + t) ^ (i + j) := (pow_add _ _ _).symm
    _ ≤ (1 + s + t) ^ M :=
        pow_le_pow_right₀ ((le_add_of_nonneg_right ht).trans' (le_add_of_nonneg_right hs)) h

/-- An upper bound of Bernoulli type: `(1 + a) ^ n + a ≤ 1 + 2 ^ n * a` for `0 ≤ a ≤ 1`, with
equality at `a = 0` and at `a = 1`. Where subtraction is available this reads
`(1 + a) ^ n ≤ 1 + (2 ^ n - 1) * a`. -/
theorem one_add_pow_add_le_one_add_two_pow_mul {α : Type*} [Semiring α] [PartialOrder α]
    [IsOrderedRing α] {a : α} (h0 : 0 ≤ a) (h1 : a ≤ 1) (n : ℕ) :
    (1 + a) ^ n + a ≤ 1 + 2 ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 + a) ^ n ≤ 2 ^ n :=
      pow_le_pow_left₀ (add_nonneg zero_le_one h0)
        ((add_le_add_right h1 1).trans_eq one_add_one_eq_two) n
    calc (1 + a) ^ (n + 1) + a = (1 + a) ^ n + a + (1 + a) ^ n * a := by
          simp only [pow_succ, mul_add, mul_one]
          ac_rfl
      _ ≤ 1 + 2 ^ n * a + 2 ^ n * a := add_le_add ih (mul_le_mul_of_nonneg_right h2 h0)
      _ = 1 + 2 ^ (n + 1) * a := by
          simp only [pow_succ, mul_two, add_mul]
          ac_rfl

/-- In an ordered semiring, `(n : α) * b` is nonnegative whenever `0 ≤ b` holds for positive
`n`. -/
theorem natCast_mul_nonneg {α : Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α]
    {n : ℕ} {b : α} (hb : 0 < n → 0 ≤ b) : 0 ≤ (n : α) * b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _) (hb hn)

/-- If `Q ≤ P`, `M ≤ c * P`, and `M * Q + c * x ≤ M * P` with `0 < c` in an ordered semiring,
then `P * Q + x ≤ P ^ 2`. Writing `P = Q + d` with `0 ≤ d`, `c * x ≤ M * d ≤ c * (P * d)` cancels
`c` to yield `x ≤ P * d`. -/
theorem mul_add_le_sq_of_mul_add_le_mul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [IsOrderedCancelAddMonoid R] [ExistsAddOfLE R] [PosMulReflectLE R] {P Q M c x : R}
    (hc : 0 < c) (hQP : Q ≤ P) (hM : M ≤ c * P) (hineq : M * Q + c * x ≤ M * P) :
    P * Q + x ≤ P ^ 2 := by
  obtain ⟨d, hP⟩ := exists_add_of_le hQP
  have hd : 0 ≤ d := (add_le_add_iff_left Q).1 (by rwa [add_zero, ← hP])
  have h1 : c * x ≤ M * d := by
    rw [hP, mul_add] at hineq
    exact le_of_add_le_add_left hineq
  have h2 : c * x ≤ c * (P * d) :=
    h1.trans ((mul_le_mul_of_nonneg_right hM hd).trans_eq (mul_assoc c P d))
  have h3 : x ≤ P * d := le_of_mul_le_mul_left h2 hc
  calc P * Q + x ≤ P * Q + P * d := add_le_add_right h3 (P * Q)
    _ = P * (Q + d) := (mul_add P Q d).symm
    _ = P ^ 2 := by rw [← hP, sq]

/-- Clipping `x` and `y` at a nonnegative cap `c` preserves the covering inequality
`c ≤ a * x + y` when `x, y ≥ 0` and `a = 0` or `1 ≤ a`. The unit-cap case is the scalar
inequality used in Alpöge's `Formalism.IncomingBounds.FlowLoadBounds.clip_dual`. -/
theorem le_mul_min_add_min {α : Type*} [Semiring α] [LinearOrder α] [IsOrderedRing α]
    {a c x y : α} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a = 0 ∨ 1 ≤ a)
    (h : c ≤ a * x + y) :
    c ≤ a * min x c + min y c := by
  have ha0 : 0 ≤ a := ha.elim (·.ge) zero_le_one.trans
  rcases le_total y c with hyc | hyc
  · rw [min_eq_left hyc]
    rcases le_total x c with hxc | hxc
    · rwa [min_eq_left hxc]
    · rw [min_eq_right hxc]
      rcases ha with rfl | ha
      · simpa using h
      · exact le_add_of_le_of_nonneg (by simpa using mul_le_mul_of_nonneg_right ha hc) hy
  · rw [min_eq_right hyc]
    exact le_add_of_nonneg_left (mul_nonneg ha0 (le_min hx hc))

end TauCeti
