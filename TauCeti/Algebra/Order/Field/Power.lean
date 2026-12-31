/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Ring.Basic

/-!
# Power bounds in ordered fields

Bernoulli's inequality bounds powers of a base near one uniformly up to a given exponent.

For `0 ≤ a` it gives `a ^ d (1 + d (1 - a)) ≤ 1`, the arithmetic-geometric mean inequality for
`d` copies of `a` and one copy of `1 + d (1 - a)`. With `a = 1 - p` this bounds the binomial
probability `n p (1 - p) ^ (n - 1)` of exactly one success in `n` independent trials by `1`, for
every `n`.

It also bounds how many natural powers of a base `0 ≤ a < 1` exceed a level `c > 0`: if
`c < a ^ d`, then `d ≤ (1 - a)⁻¹ c⁻¹`, because `a ^ d (1 + (1 - a) d) ≤ (a (2 - a)) ^ d ≤ 1`. With
`c = ε²` this bounds the dimensions `d` in which a product of `d` factors at most `a` can exceed
`ε²`.

If `0 < r ≤ c R`, the inverse power `R⁻ᵐ` is at most `cᵐ r⁻ᵐ`, and for `c ≥ 1` the difference of
`R⁻ᵐ` and `r⁻ᵐ` is at most `m cᵐ r⁻ᵐ` times the relative difference `|R² - r²| / r²` of the squares.

Two integer powers of `-1` that differ by a positive factor have the same parity,
and the factor is `1`.

## Main results

* `TauCeti.one_sub_le_pow_of_le`: if `-1 ≤ c` and `1 - p / (N + 1) ≤ c` with `0 ≤ p`, then
  `1 - p ≤ c ^ d` for every `d ≤ N + 1`.
* `TauCeti.pow_mul_one_add_mul_one_sub_le_one`: for `0 ≤ a`, `a ^ d (1 + d (1 - a)) ≤ 1`.
* `TauCeti.sub_le_mul_of_le_one_add_pow_mul`: for `-1 ≤ ε` and `0 ≤ a ≤ (1 + ε) ^ n b` with
  `0 ≤ b`, `a - b ≤ n ε a`.
* `TauCeti.natCast_mul_mul_one_sub_pow_le_one`: for `p ≤ 1`, `n p (1 - p) ^ (n - 1) ≤ 1`.
* `TauCeti.natCast_le_inv_one_sub_mul_inv_of_lt_pow`: for `0 ≤ a < 1` and `c > 0`, `c < a ^ d`
  gives `d ≤ (1 - a)⁻¹ c⁻¹`.
* `TauCeti.inv_pow_le_pow_mul_inv_pow`: `R⁻ᵐ ≤ cᵐ r⁻ᵐ` for `0 < r ≤ c R` and `c ≥ 0`.
* `TauCeti.abs_inv_pow_sub_inv_pow_le`: `|R⁻ᵐ - r⁻ᵐ| ≤ m cᵐ (|R² - r²| / r²) r⁻ᵐ` for
  `0 < r ≤ c R` and `c ≥ 1`.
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

/-- If `0 < r ≤ c R` with `c ≥ 0`, then `R⁻ᵐ ≤ cᵐ r⁻ᵐ`. -/
theorem inv_pow_le_pow_mul_inv_pow {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (m : ℕ) {c r R : 𝕜} (hc : 0 ≤ c) (hr : 0 < r) (hR : r ≤ c * R) :
    (R ^ m)⁻¹ ≤ c ^ m * (r ^ m)⁻¹ := by
  have hR0 : 0 < R := pos_of_mul_pos_right (hr.trans_le hR) hc
  have h : R⁻¹ ≤ c * r⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hR0 hr, one_mul]
    exact hR
  rw [← inv_pow, ← inv_pow, ← mul_pow]
  gcongr

/-- If `0 < r ≤ c R` with `c ≥ 1`, then `R⁻ᵐ` and `r⁻ᵐ` differ by at most
`m cᵐ (|R² - r²| / r²) r⁻ᵐ`. -/
theorem abs_inv_pow_sub_inv_pow_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (m : ℕ) {c r R : 𝕜} (hc : 1 ≤ c) (hr : 0 < r) (hR : r ≤ c * R) :
    |(R ^ m)⁻¹ - (r ^ m)⁻¹| ≤ m * c ^ m * (|R ^ 2 - r ^ 2| / r ^ 2) * (r ^ m)⁻¹ := by
  have hc0 : 0 < c := one_pos.trans_le hc
  have hR0 : 0 < R := pos_of_mul_pos_right (hr.trans_le hR) hc0.le
  have h1 : |(r / R) ^ m - 1| ≤ |r / R - 1| * m * c ^ (m - 1) := by
    have h := abs_pow_sub_pow_le (r / R) 1 m
    rw [one_pow] at h
    refine h.trans ?_
    gcongr
    rw [abs_one, abs_of_pos (div_pos hr hR0)]
    exact max_le ((div_le_iff₀ hR0).2 hR) hc
  have h2 : |r / R - 1| ≤ c * (|R ^ 2 - r ^ 2| / r ^ 2) := by
    have hsq : |R ^ 2 - r ^ 2| = |r - R| * (R + r) := by
      rw [show R ^ 2 - r ^ 2 = -(r - R) * (R + r) by ring, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < R + r)]
    rw [div_sub_one hR0.ne', abs_div, abs_of_pos hR0, hsq, ← mul_div_assoc,
      div_le_div_iff₀ hR0 (by positivity)]
    have h3 : r ^ 2 ≤ c * (R + r) * R := by
      nlinarith [mul_le_mul_of_nonneg_left hR hr.le, mul_pos hc0 (mul_pos hR0 hR0)]
    calc |r - R| * r ^ 2 ≤ |r - R| * (c * (R + r) * R) := by gcongr
      _ = c * (|r - R| * (R + r)) * R := by ring
  have h3 : (R ^ m)⁻¹ - (r ^ m)⁻¹ = ((r / R) ^ m - 1) * (r ^ m)⁻¹ := by
    rw [div_pow]
    field_simp
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < (r ^ m)⁻¹)]
  gcongr
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  calc |(r / R) ^ m - 1| ≤ |r / R - 1| * m * c ^ (m - 1) := h1
    _ ≤ c * (|R ^ 2 - r ^ 2| / r ^ 2) * m * c ^ (m - 1) := by gcongr
    _ = m * c ^ m * (|R ^ 2 - r ^ 2| / r ^ 2) := by
        rw [← mul_pow_sub_one hm.ne' c]
        ring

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
