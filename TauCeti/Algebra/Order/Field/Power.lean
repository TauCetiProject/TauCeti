/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Ring.Basic

/-!
# Power bounds in ordered fields

Bernoulli's inequality bounds powers of a base near one uniformly up to a given exponent. For a
positive base it also holds for negative integer exponents.

For `0 ≤ a` it gives `a ^ d (1 + d (1 - a)) ≤ 1`, the arithmetic-geometric mean inequality for
`d` copies of `a` and one copy of `1 + d (1 - a)`. With `a = 1 - p` this bounds the binomial
probability `n p (1 - p) ^ (n - 1)` of exactly one success in `n` independent trials by `1`, for
every `n`.

It also bounds how many natural powers of a base `0 ≤ a < 1` exceed a level `c > 0`: if
`c < a ^ d`, then `d ≤ (1 - a)⁻¹ c⁻¹`, because `a ^ d (1 + (1 - a) d) ≤ (a (2 - a)) ^ d ≤ 1`. With
`c = ε²` this bounds the dimensions `d` in which a product of `d` factors at most `a` can exceed
`ε²`.

For a base bounded below by `δ > 0`, a nonnegative constant is at most a multiple of any power of
the base, with one factor for all exponents up to a given one.

Two integer powers of `-1` that differ by a positive factor have the same parity,
and the factor is `1`.

## Main results

* `TauCeti.one_add_mul_sub_le_zpow`: for `0 < a` and `n : ℤ`, `1 + n (a - 1) ≤ a ^ n`.
* `TauCeti.add_le_mul_zpow_sub_mul`: for `0 < Q` and `0 ≤ κ`, if `T + κ ≤ T Q ^ m - m n` holds for
  `m = 1` and `m = -1`, then it holds for every integer `m ≠ 0`.
* `TauCeti.one_sub_le_pow_of_le`: if `-1 ≤ c` and `1 - p / (N + 1) ≤ c` with `0 ≤ p`, then
  `1 - p ≤ c ^ d` for every `d ≤ N + 1`.
* `TauCeti.pow_mul_one_add_mul_one_sub_le_one`: for `0 ≤ a`, `a ^ d (1 + d (1 - a)) ≤ 1`.
* `TauCeti.sub_le_mul_of_le_one_add_pow_mul`: for `-1 ≤ ε` and `0 ≤ a ≤ (1 + ε) ^ n b` with
  `0 ≤ b`, `a - b ≤ n ε a`.
* `TauCeti.natCast_mul_mul_one_sub_pow_le_one`: for `p ≤ 1`, `n p (1 - p) ^ (n - 1) ≤ 1`.
* `TauCeti.natCast_le_inv_one_sub_mul_inv_of_lt_pow`: for `0 ≤ a < 1` and `c > 0`, `c < a ^ d`
  gives `d ≤ (1 - a)⁻¹ c⁻¹`.
* `TauCeti.le_mul_pow_mul_pow_of_le`: for `0 < δ ≤ h`, `0 ≤ K` and `n ≤ m`,
  `K ≤ K (1 + δ⁻¹) ^ m h ^ n`.
* `TauCeti.eq_one_and_eq_add_two_mul_of_neg_one_zpow_eq_mul`: a positive factor between
  integer powers of `-1` is `1`, and the exponents differ by an even integer.
-/

public section

namespace TauCeti

/-- If the base is at least `1 - p / (N + 1)` and at least `-1`, then its powers with
exponents up to `N + 1` are at least `1 - p` for nonnegative `p`. -/
theorem one_sub_le_pow_of_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {p c : 𝕜} {d N : ℕ} (hp : 0 ≤ p) (hdN : d ≤ N + 1)
    (hc : -1 ≤ c) (hbase : 1 - p / (N + 1) ≤ c) :
    1 - p ≤ c ^ d := by
  have hdiv : (d : 𝕜) * (p / (N + 1)) ≤ p := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm p]
    have hd : (d : 𝕜) ≤ (N : 𝕜) + 1 := by exact_mod_cast hdN
    exact mul_le_mul_of_nonneg_right hd hp
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hbase 1) (Nat.cast_nonneg d)
  exact (by linarith : 1 - p ≤ 1 + d * (c - 1)).trans (one_add_mul_sub_le_pow hc d)

/-- For every `a ≥ 0`, `a ^ d (1 + d (1 - a)) ≤ 1`; equality holds at `a = 1`. -/
theorem pow_mul_one_add_mul_one_sub_le_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : R} (ha : 0 ≤ a) (d : ℕ) :
    a ^ d * (1 + d * (1 - a)) ≤ 1 := by
  rcases le_or_gt a 2 with h2 | h2
  · -- By Bernoulli's inequality, `a ^ d (1 + d (1 - a)) ≤ (a (2 - a)) ^ d ≤ 1`.
    have hbern : 1 + d * (1 - a) ≤ (2 - a) ^ d := by
      simpa only [show 2 - a - 1 = 1 - a by linarith] using
        one_add_mul_sub_le_pow (by linarith : (-1 : R) ≤ 2 - a) d
    calc a ^ d * (1 + d * (1 - a)) ≤ a ^ d * (2 - a) ^ d := by gcongr
      _ = (a * (2 - a)) ^ d := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (mul_two_sub_le_one a)
  · rcases d.eq_zero_or_pos with rfl | hd
    · simp
    -- For `a > 2` and `d ≥ 1` the second factor is negative.
    have hd' : (1 : R) ≤ d := by exact_mod_cast hd
    have hneg : 1 + d * (1 - a) ≤ 0 := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha d) hneg).trans zero_le_one

/-- **Bernoulli's inequality for integer exponents.** For a positive base `a`, the inequality
`1 + n (a - 1) ≤ a ^ n` of `one_add_mul_sub_le_pow` holds for every integer `n`. -/
theorem one_add_mul_sub_le_zpow {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a : R} (ha : 0 < a) (n : ℤ) : 1 + n * (a - 1) ≤ a ^ n := by
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using one_add_mul_sub_le_pow (by linarith : -1 ≤ a) j
  · have h := pow_mul_one_add_mul_one_sub_le_one ha.le j
    have hj : 1 + ((-(j : ℤ) : ℤ) : R) * (a - 1) = 1 + j * (1 - a) := by
      push_cast
      ring
    rwa [hj, zpow_neg, zpow_natCast, ← mul_one (a ^ j)⁻¹, le_inv_mul_iff₀ (pow_pos ha j)]

/-- **The minimum of `m ↦ T Q ^ m - m n` at zero.** Let `0 < Q` and `0 ≤ κ`. If the values at
`m = 1` and `m = -1` exceed the value `T` at `m = 0` by at least `κ`, then so do the values at all
integers `m ≠ 0`. -/
theorem add_le_mul_zpow_sub_mul {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {Q T n κ : R} (hQ : 0 < Q) (hκ : 0 ≤ κ) (h₁ : T + κ ≤ T * Q - n) (h₂ : T + κ ≤ T * Q⁻¹ + n)
    {m : ℤ} (hm : m ≠ 0) : T + κ ≤ T * Q ^ m - m * n := by
  rcases eq_or_ne Q 1 with rfl | hQ1
  · obtain rfl : n = 0 := by linarith
    simpa using h₁
  -- The sum of the two hypotheses is `2 κ ≤ T (Q + Q⁻¹ - 2)`, and the second factor is positive.
  have hT : 0 ≤ T := by
    have hQ2 : Q + Q⁻¹ - 2 = (Q - 1) ^ 2 * Q⁻¹ := by
      field_simp
      ring
    refine nonneg_of_mul_nonneg_left (b := Q + Q⁻¹ - 2) (by linarith) ?_
    rw [hQ2]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hQ1)) (inv_pos.2 hQ)
  -- Bernoulli's inequality for the bases `Q` and `Q⁻¹`.
  have hpos := mul_le_mul_of_nonneg_left (one_add_mul_sub_le_zpow hQ m) hT
  have hneg := mul_le_mul_of_nonneg_left (one_add_mul_sub_le_zpow (inv_pos.2 hQ) (-m)) hT
  rw [inv_zpow', neg_neg] at hneg
  push_cast at hneg
  rcases hm.lt_or_gt with hm | hm
  · have hm' : (m : R) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    nlinarith
  · have hm' : (1 : R) ≤ m := by exact_mod_cast hm
    nlinarith

/-- A rearrangement of Bernoulli's inequality: if `0 ≤ a ≤ (1 + ε) ^ n * b` with `0 ≤ b` and
`-1 ≤ ε`, then `a - b ≤ n * ε * a`. -/
theorem sub_le_mul_of_le_one_add_pow_mul {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b ε : R} (n : ℕ) (hε : -1 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ (1 + ε) ^ n * b) : a - b ≤ n * ε * a := by
  have hbern : (1 + ε) ^ n * (1 - n * ε) ≤ 1 := by
    convert pow_mul_one_add_mul_one_sub_le_one (by linarith : (0 : R) ≤ 1 + ε) n using 3
    ring
  suffices h' : a * (1 - n * ε) ≤ b by linarith
  rcases le_total 0 (1 - (n : R) * ε) with h1 | h1
  · calc a * (1 - n * ε) ≤ (1 + ε) ^ n * b * (1 - n * ε) := mul_le_mul_of_nonneg_right h h1
      _ = (1 + ε) ^ n * (1 - n * ε) * b := by ring
      _ ≤ b := mul_le_of_le_one_left hb hbern
  · exact (mul_nonpos_of_nonneg_of_nonpos ha h1).trans hb

/-- For `p ≤ 1`, the term `n p (1 - p) ^ (n - 1)` is at most `1`. For `0 ≤ p ≤ 1` this is the
probability of exactly one success in `n` independent trials. -/
theorem natCast_mul_mul_one_sub_pow_le_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : R} (hp : p ≤ 1) (n : ℕ) : n * p * (1 - p) ^ (n - 1) ≤ 1 := by
  rcases n with _ | m
  · simp
  have hr : 0 ≤ 1 - p := sub_nonneg.2 hp
  calc ((m + 1 : ℕ) : R) * p * (1 - p) ^ m
      = (1 - p) ^ m * (p + m * (1 - (1 - p))) := by push_cast; ring
    _ ≤ (1 - p) ^ m * (1 + m * (1 - (1 - p))) := by gcongr
    _ ≤ 1 := pow_mul_one_add_mul_one_sub_le_one hr m

/-- For `0 ≤ a < 1` and `c > 0`, a natural power `a ^ d` exceeds `c` only when
`d ≤ (1 - a)⁻¹ c⁻¹`. -/
theorem natCast_le_inv_one_sub_mul_inv_of_lt_pow {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {a c : 𝕜} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hc : 0 < c) {d : ℕ}
    (h : c < a ^ d) : (d : 𝕜) ≤ (1 - a)⁻¹ * c⁻¹ := by
  have hb : 0 < 1 - a := sub_pos.2 ha₁
  have hkey : c * (1 + d * (1 - a)) ≤ 1 :=
    calc c * (1 + d * (1 - a)) ≤ a ^ d * (1 + d * (1 - a)) := by
          gcongr
      _ ≤ 1 := pow_mul_one_add_mul_one_sub_le_one ha₀ d
  rw [← mul_inv, ← one_div, le_div_iff₀ (mul_pos hb hc)]
  nlinarith

/-- For a base `h` bounded below by `δ > 0`, a nonnegative constant is at most a multiple of
`h ^ n`, with one factor for all `n ≤ m`. -/
theorem le_mul_pow_mul_pow_of_le {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {K δ h : 𝕜} (hK : 0 ≤ K) (hδ : 0 < δ) (hh : δ ≤ h) {n m : ℕ}
    (hn : n ≤ m) : K ≤ K * (1 + δ⁻¹) ^ m * h ^ n := by
  have h₀ : 0 ≤ h := hδ.le.trans hh
  have h₁ : 1 ≤ (1 + δ⁻¹) * h := by
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_of_le h₀ ((one_le_inv_mul₀ hδ).2 hh)
  calc K ≤ K * ((1 + δ⁻¹) * h) ^ n := le_mul_of_one_le_right hK (one_le_pow₀ h₁)
    _ = K * (1 + δ⁻¹) ^ n * h ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ K * (1 + δ⁻¹) ^ m * h ^ n := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

/-- If two integer powers of `-1` differ by a positive factor, the factor is `1` and the
exponents differ by an even integer. -/
theorem eq_one_and_eq_add_two_mul_of_neg_one_zpow_eq_mul
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {a b : ℤ} {r : R} (hr : 0 < r)
    (heq : (-1 : R) ^ a = r * (-1 : R) ^ b) : r = 1 ∧ ∃ k : ℤ, a = b + 2 * k := by
  have hr₁ : r = 1 := by
    have h := congrArg abs heq
    simpa only [abs_neg_one_zpow, abs_mul, abs_of_pos hr, mul_one] using h.symm
  have hparity : Even a ↔ Even b := by
    rw [hr₁, one_mul, neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at heq
    by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb] at heq ⊢ <;> linarith
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Int.even_sub.mpr hparity)
  exact ⟨hr₁, k, by omega⟩

end TauCeti
