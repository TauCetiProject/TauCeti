/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power bounds in ordered fields

Bernoulli's inequality bounds powers of a base near one uniformly up to a given exponent.

It also bounds how many natural powers of a base `0 ≤ a < 1` exceed a level `c > 0`: if
`c < a ^ d`, then `d ≤ (1 - a)⁻¹ c⁻¹`, because `a ^ d (1 + (1 - a) d) ≤ (a (2 - a)) ^ d ≤ 1`. With
`c = ε²` this bounds the dimensions `d` in which a product of `d` factors at most `a` can exceed
`ε²`.

Two integer powers of `-1` that differ by a positive factor have the same parity,
and the factor is `1`.

If `0 < x`, `x ≤ a` and `x⁻¹ ≤ a`, then every integer power `x ^ j` lies between
`(a ^ |j|)⁻¹` and `a ^ |j|`.

## Main results

* `TauCeti.one_sub_le_pow_of_le`: if `-1 ≤ c` and `1 - p / (N + 1) ≤ c` with `0 ≤ p`, then
  `1 - p ≤ c ^ d` for every `d ≤ N + 1`.
* `TauCeti.natCast_le_inv_one_sub_mul_inv_of_lt_pow`: for `0 ≤ a < 1` and `c > 0`, `c < a ^ d`
  gives `d ≤ (1 - a)⁻¹ c⁻¹`.
* `TauCeti.eq_one_and_eq_add_two_mul_of_neg_one_zpow_eq_mul`: a positive factor between
  integer powers of `-1` is `1`, and the exponents differ by an even integer.
* `TauCeti.zpow_mem_Icc_of_le_of_inv_le`: for `0 < x` with `x ≤ a` and `x⁻¹ ≤ a`,
  `(a ^ |j|)⁻¹ ≤ x ^ j ≤ a ^ |j|` for every integer `j`.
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

/-- For `0 ≤ a < 1` and `c > 0`, a natural power `a ^ d` exceeds `c` only when
`d ≤ (1 - a)⁻¹ c⁻¹`. -/
theorem natCast_le_inv_one_sub_mul_inv_of_lt_pow {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {a c : 𝕜} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hc : 0 < c) {d : ℕ}
    (h : c < a ^ d) : (d : 𝕜) ≤ (1 - a)⁻¹ * c⁻¹ := by
  have hb : 0 < 1 - a := sub_pos.2 ha₁
  -- By Bernoulli's inequality, `a ^ d (1 + (1 - a) d) ≤ (a (2 - a)) ^ d ≤ 1`.
  have hbern : 1 + d * (1 - a) ≤ (1 + (1 - a)) ^ d := one_add_mul_le_pow (by linarith) d
  have hprod : a ^ d * (1 + (1 - a)) ^ d ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hkey : c * (1 + d * (1 - a)) ≤ 1 :=
    calc c * (1 + d * (1 - a)) ≤ a ^ d * (1 + (1 - a)) ^ d := by
          gcongr
      _ ≤ 1 := hprod
  rw [← mul_inv, ← one_div, le_div_iff₀ (mul_pos hb hc)]
  nlinarith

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

/-- The integer powers of a positive `x` with `x ≤ a` and `x⁻¹ ≤ a` satisfy
`(a ^ |j|)⁻¹ ≤ x ^ j ≤ a ^ |j|`. -/
theorem zpow_mem_Icc_of_le_of_inv_le {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {x a : 𝕜} (hx : 0 < x) (hxa : x ≤ a) (hxa' : x⁻¹ ≤ a) (j : ℤ) :
    x ^ j ∈ Set.Icc (a ^ j.natAbs)⁻¹ (a ^ j.natAbs) := by
  have hax : a⁻¹ ≤ x := inv_le_of_inv_le₀ hx hxa'
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simp only [zpow_natCast, Int.natAbs_natCast]
    exact ⟨inv_pow a m ▸ pow_le_pow_left₀ (inv_nonneg.mpr (hx.le.trans hxa)) hax m,
      pow_le_pow_left₀ hx.le hxa m⟩
  · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact ⟨inv_anti₀ (pow_pos hx m) (pow_le_pow_left₀ hx.le hxa m),
      inv_pow x m ▸ pow_le_pow_left₀ (inv_nonneg.mpr hx.le) hxa' m⟩

end TauCeti
