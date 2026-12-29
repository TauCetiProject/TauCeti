/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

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

In a linearly ordered semiring, clipping two nonnegative elements `x`, `y` at `1` preserves a
lower bound `1 ≤ a x + y` when `a = 0` or `1 ≤ a`. This caps a dual certificate of a covering
linear programme at `1` without losing feasibility.

A piecewise lower bound for `c`, using `b ≤ c` when `b ≤ z` and `y * b ≤ c` otherwise,
preserves the common bound `a` after taking the minimum with `x`.

In a linearly ordered commutative semiring with `ExistsAddOfLE`, `MulPosStrictMono` and
`AddLeftReflectLE` (the assumptions of Mathlib's `two_mul_le_add_sq`, whose `AddLeftMono` follows
from the others), equality holds in the AM-GM inequality `2 * a * b ≤ a ^ 2 + b ^ 2` only for
`a = b`.

In a linearly ordered ring, `x (2 - x) = 1 - (x - 1) ^ 2` is at most `1`.

In a linearly ordered commutative ring, `s (n + 1) ≤ ε` with `n, s ≥ 0` and `ε > 0` gives
`n s² < ε²`, turning a linear smallness bound into the quadratic one used for points near the
faces of a Morse box, where `n` is the dimension.

In a linearly ordered ring, the clamp `c = min b (max a z)` of `z` to an interval `[a, b]`
satisfies `(z - c) * (u - c) ≤ 0` for every `u` of the interval: if `z` lies outside the interval,
then `c` is the endpoint between `z` and `u`. This is the variational inequality that
characterizes the nearest point of an interval, and pointwise that of a box of functions.

In a linearly ordered semiring where `a ≤ b` gives `b = a + d` for some `d` (`ExistsAddOfLE`), such
as a linearly ordered ring, `a b ≥ 0` and `b c ≥ 0` with `b ≠ 0` give `a c ≥ 0`: two elements that
do not have the sign opposite to that of a nonzero `b` do not have opposite signs.
This is the transitivity of not changing sign through a vertex where a function is nonzero, used
for the nodal domains of graph eigenvectors.

In an ordered commutative ring, mixing two ordered pairs `0 ≤ b ≤ a` and `0 ≤ b' ≤ a'` with
weights `l, m ∈ [0, 1]` and multiplying gives at least the mixture of the products with weight
`l m`: `l m a a' + (1 - l m) b b' ≤ (l a + (1 - l) b) (m a' + (1 - m) b')`. With the pivotal
decomposition of a reliability function, this is the induction step of the product inequality.

In a linearly ordered ring, a monotone map `f` satisfies `f c * a ≤ f t * a` whenever
`(t - c) * a ≥ 0`: the multiplier `a` has the sign of `t - c`. This is the pointwise step of a
Neyman–Pearson comparison, with `f` the exponential and `a` the difference of two tests.

A strict convex combination of two scalars can vanish with a nonzero endpoint only when the
endpoints have opposite signs. Conversely, in a linearly ordered semiring with `ExistsAddOfLE`, such
as a linearly ordered ring, a combination `s * a + t * b` with nonnegative weights, not both zero,
of two elements of the same sign is nonzero.

## Main results

* `TauCeti.opposite_signs_of_convex_combination_eq_zero` gives the scalar sign criterion.
* `TauCeti.one_sub_mul_add_mul_one_sub_eq_zero_iff` and
  `TauCeti.one_sub_mul_add_mul_one_sub_eq_one_iff` characterize when
  `(1 - a) * r + a * (1 - r)` is `0` or `1`, for `0 ≤ a ≤ 1` and `0 ≤ r < 1`.
* `TauCeti.mul_add_mul_ne_zero_of_mul_pos`: a nonnegative combination, with weights not both
  zero, of two elements of the same sign is nonzero.

* `TauCeti.ite_inv_zpow_ite_mul_pos`: nonzero rescaling of a nonzero scalar preserves its
  sign-dependent group power when negative scaling inverts the base.
* `TauCeti.ite_and_mul_lt_zero`: the sign factor `if p ∧ x < 0 then -1 else 1` is multiplicative
  in `x` over nonzero factors.
* `TauCeti.neg_lt_of_neg_lt_mul`: `-c < a` from `-c < a * p` for `0 ≤ c` and `1 ≤ p`.
* `TauCeti.one_add_pow_mul_one_add_pow_le`: `(1 + s) ^ i (1 + t) ^ j ≤ (1 + s + t) ^ M` for
  `s, t ≥ 0` and `i + j ≤ M`.
* `TauCeti.two_mul_eq_add_sq_iff`: `2 * a * b = a ^ 2 + b ^ 2` exactly when `a = b`.
* `TauCeti.mul_two_sub_le_one`: `x * (2 - x) ≤ 1`.
* `TauCeti.one_add_pow_add_le_one_add_two_pow_mul`: `(1 + a) ^ n + a ≤ 1 + 2 ^ n a` for
  `0 ≤ a ≤ 1`.
* `TauCeti.natCast_mul_nonneg`: `0 ≤ (n : α) * b` when `0 < n → 0 ≤ b`.
* `TauCeti.le_mul_min_add_min`: `c ≤ a min(x, c) + min(y, c)` from `c ≤ a x + y` for
  `c, x, y ≥ 0` and `a = 0 ∨ 1 ≤ a`.
* `TauCeti.le_min_of_le_of_mul_le`: piecewise lower bounds preserve `a ≤ min x c`.
* `TauCeti.mul_sq_lt_sq_of_mul_add_one_le`: `n s² < ε²` from `s (n + 1) ≤ ε` for `n, s ≥ 0` and
  `ε > 0`.
* `TauCeti.le_sq_of_one_sub_add_le_of_mul_le_sq` bounds a scaled quadratic step by `q²`.
* `TauCeti.sub_min_max_mul_sub_min_max_nonpos`: `(z - c) * (u - c) ≤ 0` for `a ≤ u ≤ b`, where
  `c = min b (max a z)` is `z` clamped to `[a, b]`.
* `TauCeti.max_mul_max_lt_of_mul_lt`: `max a 0 * max b 0 < c` from `0 < c` and `a * b < c`, and
  its scaled variant `TauCeti.max_mul_two_mul_max_lt_of_mul_two_mul_lt`.
* `TauCeti.mul_nonneg_of_mul_nonneg_of_mul_nonneg`: `0 ≤ a c` from `0 ≤ a b`, `0 ≤ b c` and
  `b ≠ 0`.
* `TauCeti.mul_add_mul_le_mul`: `l m a a' + (1 - l m) b b'` is at most
  `(l a + (1 - l) b) (m a' + (1 - m) b')` for `0 ≤ b ≤ a`, `0 ≤ b' ≤ a'` and `l, m ∈ [0, 1]`.
* `Monotone.mul_le_mul_of_sub_mul_nonneg`: `f c * a ≤ f t * a` for monotone `f` when
  `(t - c) * a ≥ 0`.
-/

public section

namespace TauCeti

/-- Piecewise bounds through `b` and `y * z` preserve `a ≤ min x c`. -/
theorem le_min_of_le_of_mul_le {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]
    {a b c x y z : R} (hy : 0 ≤ y) (hax : a ≤ x)
    (hab : a ≤ b) (hayz : a ≤ y * z) (hybc : y * b ≤ c)
    (hbc : b ≤ z → b ≤ c) : a ≤ min x c := by
  apply le_min hax
  rcases le_or_gt b z with hbz | hbz
  · exact hab.trans (hbc hbz)
  · exact hayz.trans ((mul_le_mul_of_nonneg_left hbz.le hy).trans hybc)

/-- Nonzero rescaling preserves the group power with exponent `-1` for positive values and `1`
for negative values, provided negative rescaling inverts the group element. -/
theorem ite_inv_zpow_ite_mul_pos {S G : Type*} [Ring S] [LinearOrder S] [IsStrictOrderedRing S]
    [Group G] {v r : S} (hv : v ≠ 0) (hr : r ≠ 0) (g : G) :
    (if 0 < r then g else g⁻¹) ^ (if 0 < r * v then -1 else 1 : ℤ) =
      g ^ (if 0 < v then -1 else 1 : ℤ) := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · simp [hneg.not_gt, hvneg.not_gt, mul_pos_of_neg_of_neg hneg hvneg]
    · simp [hneg.not_gt, hvpos, (mul_neg_of_neg_of_pos hneg hvpos).not_gt]
  · simp [hpos, mul_pos_iff_of_pos_left hpos]

/-- The sign factor `if p ∧ x < 0 then -1 else 1` is multiplicative in `x` over nonzero factors. -/
theorem ite_and_mul_lt_zero {α β : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
    [MulOneClass β] [HasDistribNeg β] {p : Prop} [Decidable p] {x y : α}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (if p ∧ x * y < 0 then (-1 : β) else 1) =
      (if p ∧ x < 0 then (-1 : β) else 1) * (if p ∧ y < 0 then (-1 : β) else 1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy <;> by_cases hp : p <;>
    simp [hp, hx, hy, hx.not_gt, hy.not_gt, mul_neg_iff]

/-- For `c ≥ 0` and `p ≥ 1`, the condition `a p > -c` implies `a > -c`, since multiplying a
negative `a` by `p` only decreases it. With `c` the dimension of the space: when `‖x‖ ^ a` is
locally `Lᵖ`, it is also locally integrable. -/
theorem neg_lt_of_neg_lt_mul {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {a p c : α} (hc : 0 ≤ c) (hp : 1 ≤ p) (h : -c < a * p) : -c < a := by
  nlinarith

/-- In a linearly ordered ring, `x * (2 - x) ≤ 1`, with equality at `x = 1`. -/
theorem mul_two_sub_le_one {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (x : R) :
    x * (2 - x) ≤ 1 := by
  rw [show x * (2 - x) = 1 - (x - 1) ^ 2 by noncomm_ring]
  exact sub_le_self _ (sq_nonneg _)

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

/-- The equality case of the AM-GM inequality `2 * a * b ≤ a ^ 2 + b ^ 2`: in a linearly ordered
commutative semiring with `ExistsAddOfLE`, `MulPosStrictMono` and `AddLeftReflectLE` (the
assumptions of Mathlib's `two_mul_le_add_sq`, whose `AddLeftMono` follows from the others),
equality holds exactly when `a = b`. -/
theorem two_mul_eq_add_sq_iff {R : Type*} [CommSemiring R] [LinearOrder R] [ExistsAddOfLE R]
    [MulPosStrictMono R] [AddLeftReflectLE R] {a b : R} :
    2 * a * b = a ^ 2 + b ^ 2 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sq, two_mul, add_mul]⟩
  -- In a linear order `AddLeftReflectLE` gives strict monotonicity, hence monotonicity.
  have : AddLeftMono R := addLeftMono_of_addLeftStrictMono R
  have h' : a * b + b * a = a * a + b * b := by
    rw [mul_comm b a, ← two_mul, ← mul_assoc, h, sq, sq]
  -- If `a ≠ b`, the rearrangement inequality makes `a * b + b * a < a * a + b * b` strict.
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h' (mul_add_mul_lt_mul_add_mul hab hab).ne
  · exact hab
  · exact absurd h' (mul_add_mul_lt_mul_add_mul' hab hab).ne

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

/-- In a linearly ordered commutative ring, a bound `s (n + 1) ≤ ε` with `n, s ≥ 0` and `ε > 0`
gives `n s² < ε²`: indeed `n s² < (s (n + 1))²` unless `s = 0`. -/
theorem mul_sq_lt_sq_of_mul_add_one_le {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] {n s ε : α} (hn : 0 ≤ n) (hs : 0 ≤ s) (hε : 0 < ε)
    (h : s * (n + 1) ≤ ε) : n * s ^ 2 < ε ^ 2 := by
  have h₁ : (s * (n + 1)) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (mul_nonneg hs (by linarith)) h 2
  rcases hs.eq_or_lt with rfl | hs'
  · simpa using pow_pos hε 2
  · nlinarith [mul_pos hs' hs', mul_nonneg hn (mul_nonneg hs hs),
      mul_nonneg (mul_nonneg hn hn) (mul_nonneg hs hs)]

/-- If `0 ≤ u ≤ q ≤ 1` and `d > 0` is at least `1 - q + u`, then `d * v ≤ u²` gives `v ≤ q²`. -/
theorem le_sq_of_one_sub_add_le_of_mul_le_sq {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [PosMulReflectLE R] {u v q d : R} (hu : 0 ≤ u) (huq : u ≤ q)
    (hq : q ≤ 1) (hd : 0 < d) (hgap : 1 - q + u ≤ d) (hstep : d * v ≤ u ^ 2) :
    v ≤ q ^ 2 := by
  have hu' : u ≤ d * q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hgap (hu.trans huq))
    rw [add_mul, sub_mul, one_mul, ← sub_le_iff_le_add]
    simpa only [mul_one_sub] using mul_le_mul_of_nonneg_right huq (sub_nonneg.mpr hq)
  apply le_of_mul_le_mul_left _ hd
  rw [pow_two] at hstep
  rw [pow_two, ← mul_assoc]
  exact hstep.trans (mul_le_mul hu' huq hu (hu.trans hu'))

/-- The clamp `c = min b (max a z)` of `z` to the interval `[a, b]` lies between `z` and every
point `u` of the interval: `(z - c) * (u - c) ≤ 0`. -/
theorem sub_min_max_mul_sub_min_max_nonpos {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    {a b u : R} (hau : a ≤ u) (hub : u ≤ b) (z : R) :
    (z - min b (max a z)) * (u - min b (max a z)) ≤ 0 := by
  rcases le_total z a with hza | haz
  · rw [max_eq_left hza, min_eq_right (hau.trans hub)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hza) (sub_nonneg.mpr hau)
  · rw [max_eq_right haz]
    rcases le_total z b with hzb | hbz
    · rw [min_eq_right hzb, sub_self, zero_mul]
    · rw [min_eq_left hbz]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbz) (sub_nonpos.mpr hub)

/-- In a linearly ordered `MulZeroClass`, replacing both factors of `a * b < c` (with `0 < c`)
by their nonnegative parts `max · 0` preserves the strict upper bound `c`. -/
theorem max_mul_max_lt_of_mul_lt {α : Type*} [MulZeroClass α] [LinearOrder α]
    {a b c : α} (hc : 0 < c) (h : a * b < c) :
    max a 0 * max b 0 < c := by
  rcases max_choice a 0 with ha | ha <;> rcases max_choice b 0 with hb | hb <;>
    rw [ha, hb]
  · exact h
  · simpa using hc
  · simpa using hc
  · simpa using hc

/-- A scaled variant of `TauCeti.max_mul_max_lt_of_mul_lt`: `a * (2 * b) < c` with `0 < c` gives
`max a 0 * (2 * max b 0) < c`. -/
theorem max_mul_two_mul_max_lt_of_mul_two_mul_lt {α : Type*} [Semiring α] [LinearOrder α]
    [IsOrderedRing α] {a b c : α} (hc : 0 < c) (h : a * (2 * b) < c) :
    max a 0 * (2 * max b 0) < c := by
  have := max_mul_max_lt_of_mul_lt hc h
  rwa [show max (2 * b) 0 = 2 * max b 0 by
    rw [mul_max_of_nonneg _ _ zero_le_two, mul_zero]] at this

/-- If `a b ≥ 0` and `b c ≥ 0` with `b ≠ 0`, then `a c ≥ 0`: neither `a` nor `c` has the sign
opposite to that of `b`. -/
theorem mul_nonneg_of_mul_nonneg_of_mul_nonneg {α : Type*} [Semiring α] [LinearOrder α]
    [IsStrictOrderedRing α] [ExistsAddOfLE α] {a b c : α} (hab : 0 ≤ a * b) (hbc : 0 ≤ b * c)
    (hb : b ≠ 0) : 0 ≤ a * c := by
  rcases hb.lt_or_gt with hb | hb
  · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left hab hb)
      (nonpos_of_mul_nonneg_right hbc hb)
  · exact mul_nonneg (nonneg_of_mul_nonneg_left hab hb) (nonneg_of_mul_nonneg_right hbc hb)

/-- Mixing two ordered pairs `0 ≤ b ≤ a` and `0 ≤ b' ≤ a'` with weights `l, m ∈ [0, 1]`: for
`A = l a + (1 - l) b` and `A' = m a' + (1 - m) b'`, the product `A A'` is at least
`l m a a' + (1 - l m) b b'`. The difference is `l (1 - m) b' (a - b) + (1 - l) m b (a' - b')`. -/
theorem mul_add_mul_le_mul {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {a b a' b' l m : R} (hb : 0 ≤ b) (hba : b ≤ a) (hb' : 0 ≤ b') (hba' : b' ≤ a')
    (hl : l ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) :
    l * m * (a * a') + (1 - l * m) * (b * b') ≤
      (l * a + (1 - l) * b) * (m * a' + (1 - m) * b') := by
  have e : (l * a + (1 - l) * b) * (m * a' + (1 - m) * b') -
      (l * m * (a * a') + (1 - l * m) * (b * b')) =
      l * (1 - m) * b' * (a - b) + (1 - l) * m * b * (a' - b') := by ring
  have h₁ : 0 ≤ l * (1 - m) * b' * (a - b) :=
    mul_nonneg (mul_nonneg (mul_nonneg hl.1 (sub_nonneg.2 hm.2)) hb') (sub_nonneg.2 hba)
  have h₂ : 0 ≤ (1 - l) * m * b * (a' - b') :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hl.2) hm.1) hb) (sub_nonneg.2 hba')
  rw [← sub_nonneg, e]
  exact add_nonneg h₁ h₂

/-- For `0 ≤ a ≤ 1` and `0 ≤ r < 1`, `(1 - a) * r + a * (1 - r)` vanishes exactly when
`a = 0 ∧ r = 0`. -/
theorem one_sub_mul_add_mul_one_sub_eq_zero_iff {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {a r : R} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - a) * r + a * (1 - r) = 0 ↔ a = 0 ∧ r = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · simpa [ha] using h
    · have ha' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have : 0 < a * (1 - r) := mul_pos ha' (sub_pos.mpr hr1)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hr0]
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- For `0 ≤ a ≤ 1` and `0 ≤ r < 1`, `(1 - a) * r + a * (1 - r)` equals one exactly when
`a = 1 ∧ r = 0`. -/
theorem one_sub_mul_add_mul_one_sub_eq_one_iff {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {a r : R} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - a) * r + a * (1 - r) = 1 ↔ a = 1 ∧ r = 0 := by
  constructor
  · intro h
    by_cases ha : a = 1
    · simpa [ha] using h
    · have ha' : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha1 ha)
      have : 0 < (1 - a) * (1 - r) := mul_pos ha' (sub_pos.mpr hr1)
      nlinarith [mul_nonneg ha0 hr0]
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- If a strict convex combination of two scalars is zero and one endpoint is nonzero,
the endpoints have opposite signs. -/
theorem opposite_signs_of_convex_combination_eq_zero {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {r x y : K} (hr : r ∈ Set.Ioo 0 1) (hx : x ≠ 0)
    (hz : (1 - r) * x + r * y = 0) : (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) := by
  rcases hx.lt_or_gt with h | h
  · exact Or.inl ⟨h, by nlinarith [hr.1, hr.2]⟩
  · exact Or.inr ⟨h, by nlinarith [hr.1, hr.2]⟩

/-- A combination `s * a + t * b` with nonnegative weights, not both zero, of two elements `a`
and `b` of the same sign is nonzero. -/
theorem mul_add_mul_ne_zero_of_mul_pos {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {a b s t : R} (hab : 0 < a * b) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : 0 < s + t) : s * a + t * b ≠ 0 := by
  have hst' : 0 < s ∨ 0 < t := by
    by_contra! h
    exact hst.not_ge (add_nonpos h.1 h.2)
  rcases mul_pos_iff.1 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ne_of_gt ?_
    rcases hst' with hs' | ht'
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' ha) (mul_nonneg ht hb.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs ha.le) (mul_pos ht' hb)
  · refine ne_of_lt ?_
    rcases hst' with hs' | ht'
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs' ha)
        (mul_nonpos_of_nonneg_of_nonpos ht hb.le)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs ha.le)
        (mul_neg_of_pos_of_neg ht' hb)

/-- The cubic arithmetic-geometric mean inequality with two equal inputs. -/
theorem twenty_seven_mul_sq_mul_le_two_mul_add_cube {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    27 * a ^ 2 * b ≤ (2 * a + b) ^ 3 := by
  rw [← sub_nonneg, show (2 * a + b) ^ 3 - 27 * a ^ 2 * b = (8 * a + b) * (a - b) ^ 2 by ring]
  exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) ha) hb) (sq_nonneg _)

end TauCeti

namespace Monotone

/-- A monotone map respects the sign of a multiplier: if `(t - c) * a ≥ 0`, then
`f c * a ≤ f t * a`. -/
theorem mul_le_mul_of_sub_mul_nonneg {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
    {f : α → α} (hf : Monotone f) {t c a : α} (h : 0 ≤ (t - c) * a) : f c * a ≤ f t * a := by
  rcases lt_trichotomy c t with hct | rfl | hct
  · exact mul_le_mul_of_nonneg_right (hf hct.le) (nonneg_of_mul_nonneg_right h (sub_pos.2 hct))
  · exact le_rfl
  · refine mul_le_mul_of_nonpos_right (hf hct.le) (le_of_not_gt fun ha ↦ ?_)
    exact (mul_neg_of_neg_of_pos (sub_neg.2 hct) ha).not_ge h

end Monotone
