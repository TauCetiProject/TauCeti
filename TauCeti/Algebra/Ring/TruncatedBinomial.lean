/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Sum

/-!
# Truncated binomial expansions

For commuting elements `x` and `y` of a ring, `(x + y) ^ m` agrees modulo `x ^ n` with the part
`∑_{k < n} C(m, k) x ^ k y ^ (m - k)` of its binomial expansion. In a commutative ring, the case
`y = 1` expands the powers of an element `q` that is congruent to `1` modulo `h` and is known modulo
a power of `h`; the second-order case is recorded, together with the second-order expansion of the
sums `∑ᵢ t ^ mᵢ q ^ nᵢ` for two such elements `t` and `q`.

## Main results

* `Commute.pow_dvd_add_pow_sub_sum`: `x ^ n` divides
  `(x + y) ^ m - ∑_{k < n} C(m, k) x ^ k y ^ (m - k)` when `x` and `y` commute.
* `TauCeti.pow_three_dvd_pow_sub`: if `q ≡ 1 + x h + y h²` modulo `h³`, then
  `q ^ m ≡ 1 + m x h + (m y + C(m, 2) x²) h²` modulo `h³`.
* `TauCeti.pow_three_dvd_sum_pow_mul_pow_sub`: the second-order expansion of `∑ᵢ t ^ mᵢ q ^ nᵢ`.
* `TauCeti.pow_three_dvd_sum_pow_val_mul_pow_sub`: the case `∑_{j < N} t ^ j q ^ dⱼ`, in which the
  sums of binomial coefficients of the exponents of `t` are evaluated.
-/

public section

open Finset

/-- **The truncated binomial expansion**: if `x` and `y` commute in a ring, then `x ^ n` divides the
difference of `(x + y) ^ m` and the terms of its binomial expansion of degree less than `n`
in `x`. -/
theorem Commute.pow_dvd_add_pow_sub_sum {R : Type*} [Ring R] {x y : R} (h : Commute x y)
    (n m : ℕ) :
    x ^ n ∣ (x + y) ^ m - ∑ k ∈ range n, x ^ k * y ^ (m - k) * (m.choose k : R) := by
  have hsum : (x + y) ^ m =
      ∑ k ∈ range (n + (m + 1)), x ^ k * y ^ (m - k) * (m.choose k : R) := by
    rw [h.add_pow]
    refine sum_subset (range_mono (Nat.le_add_left _ _)) fun k _ hk ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]
  rw [hsum, sum_range_add, add_sub_cancel_left]
  refine dvd_sum fun k _ ↦ ?_
  rw [pow_add, mul_assoc, mul_assoc]
  exact dvd_mul_right _ _

namespace TauCeti

/-- **The second-order expansion of a power**: in a commutative ring, if `q ≡ 1 + x h + y h²`
modulo `h³`, then `q ^ m ≡ 1 + m x h + (m y + C(m, 2) x²) h²` modulo `h³`. -/
theorem pow_three_dvd_pow_sub {R : Type*} [CommRing R] {h q x y : R}
    (hq : h ^ 3 ∣ q - (1 + x * h + y * h ^ 2)) (m : ℕ) :
    h ^ 3 ∣ q ^ m - (1 + m * x * h + (m * y + m.choose 2 * x ^ 2) * h ^ 2) := by
  obtain ⟨s, hs⟩ := hq
  -- Expand at `q - 1 = h u`; only the terms of degree less than `3` in `q - 1` contribute.
  set u := x + y * h + s * h ^ 2 with hu
  have hqu : q = h * u + 1 := by rw [hu]; linear_combination hs
  obtain ⟨r, hr⟩ := (Commute.one_right (h * u)).pow_dvd_add_pow_sub_sum 3 m
  rw [← hqu] at hr
  simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_pow, pow_zero, pow_one, mul_one, zero_add] at hr
  refine ⟨u ^ 3 * r + m * s + m.choose 2 * ((y + s * h) * (u + x)), ?_⟩
  linear_combination hr + (m * h + m.choose 2 * h ^ 2 * (u + x)) * hu

/-- **The second-order expansion of a sum of products of powers**: in a commutative ring, if
`t ≡ 1 + x h + y h²` and `q ≡ 1 + z h + w h²` modulo `h³`, then `∑ᵢ t ^ mᵢ q ^ nᵢ`, over `i` in a
finite set `s`, is congruent modulo `h³` to
`|s| + (x ∑ᵢ mᵢ + z ∑ᵢ nᵢ) h` plus
`(y ∑ᵢ mᵢ + x² ∑ᵢ C(mᵢ, 2) + w ∑ᵢ nᵢ + z² ∑ᵢ C(nᵢ, 2) + x z ∑ᵢ mᵢ nᵢ) h²`. -/
theorem pow_three_dvd_sum_pow_mul_pow_sub {R : Type*} [CommRing R] {h t q x y z w : R}
    (ht : h ^ 3 ∣ t - (1 + x * h + y * h ^ 2)) (hq : h ^ 3 ∣ q - (1 + z * h + w * h ^ 2))
    {ι : Type*} (s : Finset ι) (m n : ι → ℕ) :
    h ^ 3 ∣ ∑ i ∈ s, t ^ m i * q ^ n i -
      (#s + (x * ∑ i ∈ s, (m i : R) + z * ∑ i ∈ s, (n i : R)) * h +
        (y * ∑ i ∈ s, (m i : R) + x ^ 2 * ∑ i ∈ s, ((m i).choose 2 : R) +
          w * ∑ i ∈ s, (n i : R) + z ^ 2 * ∑ i ∈ s, ((n i).choose 2 : R) +
          x * z * ∑ i ∈ s, (m i * n i : R)) * h ^ 2) := by
  have hterm (i : ι) : h ^ 3 ∣ t ^ m i * q ^ n i -
      (1 + (x * m i + z * n i) * h + (y * m i + x ^ 2 * (m i).choose 2 +
        w * n i + z ^ 2 * (n i).choose 2 + x * z * (m i * n i)) * h ^ 2) := by
    obtain ⟨r, hr⟩ := dvd_mul_sub_mul (pow_three_dvd_pow_sub ht (m i))
      (pow_three_dvd_pow_sub hq (n i))
    -- The remaining multiples of `h³` are the products of the terms of total degree `3` and `4`.
    refine ⟨r + m i * x * (n i * w + (n i).choose 2 * z ^ 2) +
      (m i * y + (m i).choose 2 * x ^ 2) * (n i * z) +
      (m i * y + (m i).choose 2 * x ^ 2) * (n i * w + (n i).choose 2 * z ^ 2) * h, ?_⟩
    linear_combination hr
  simpa only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
    mul_one] using dvd_sum fun i (_ : i ∈ s) ↦ hterm i

/-- **The second-order expansion of `∑_{j < N} t ^ j q ^ dⱼ`**: in a commutative ring, if
`t ≡ 1 + x h + y h²` and `q ≡ 1 + z h + w h²` modulo `h³`, then this sum is congruent modulo `h³` to
`N + (x C(N, 2) + z ∑ⱼ dⱼ) h` plus
`(y C(N, 2) + x² C(N, 3) + w ∑ⱼ dⱼ + z² ∑ⱼ C(dⱼ, 2) + x z ∑ⱼ j dⱼ) h²`. -/
theorem pow_three_dvd_sum_pow_val_mul_pow_sub {R : Type*} [CommRing R] {h t q x y z w : R}
    (ht : h ^ 3 ∣ t - (1 + x * h + y * h ^ 2)) (hq : h ^ 3 ∣ q - (1 + z * h + w * h ^ 2))
    {N : ℕ} (d : Fin N → ℕ) :
    h ^ 3 ∣ ∑ j : Fin N, t ^ (j : ℕ) * q ^ d j -
      (N + (x * N.choose 2 + z * ∑ j, (d j : R)) * h +
        (y * N.choose 2 + x ^ 2 * N.choose 3 + w * ∑ j, (d j : R) +
          z ^ 2 * ∑ j, ((d j).choose 2 : R) + x * z * ∑ j : Fin N, (j * d j : R)) * h ^ 2) := by
  have hsum (k : ℕ) : ∑ j : Fin N, ((j : ℕ).choose k : R) = N.choose (k + 1) := by
    rw [Fin.sum_univ_eq_sum_range fun j ↦ (j.choose k : R), ← Nat.cast_sum,
      Nat.sum_range_choose_right]
  have hsum_val : ∑ j : Fin N, ((j : ℕ) : R) = N.choose 2 := by
    simpa only [Nat.choose_one_right] using hsum 1
  simpa only [hsum, hsum_val, card_univ, Fintype.card_fin] using
    pow_three_dvd_sum_pow_mul_pow_sub ht hq univ (fun j : Fin N ↦ (j : ℕ)) d

end TauCeti
