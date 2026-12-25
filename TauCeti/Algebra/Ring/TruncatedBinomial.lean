/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Data.Nat.Choose.Sum

/-!
# Truncated binomial expansions

For commuting elements `x` and `y` of a semiring, we split the binomial expansion of `(x + y) ^ m`
into the terms of degree less than `n` in `x` and `x ^ n` times an explicit tail. In a ring this
gives the corresponding congruence modulo `x ^ n`. In a commutative ring, the case
`y = 1` expands the powers of an element `q` that is congruent to `1` modulo `h` and is known modulo
a power of `h`; the second-order case is recorded, together with the second-order expansion of the
sums `∑ᵢ t ^ mᵢ q ^ nᵢ` for two such elements `t` and `q`.

## Main results

* `Commute.add_pow_eq_sum_add_pow_mul` splits the expansion at degree `n` in a semiring.
* `TauCeti.one_add_pow_eq_one_add_mul_add_sq_mul` gives the terms of degrees zero and one in
  `(1 + x) ^ m` and the cofactor of `x ^ 2`.
* `TauCeti.one_add_pow_mul_pow_eq`: `(1 + n ^ (j + 1) y) ^ n = 1 + n ^ (j + 2) B`, with an explicit
  `B = y + ∑ᵢ C(n, i + 2) n ^ (i (j + 1) + j) y ^ (i + 2)`.
* `TauCeti.geom_sum_one_add_eq_sum_add_pow_mul`: the `k`-th order truncation of
  `∑_{j < r} (1 + x) ^ j` in any semiring, and its second-order case
  `TauCeti.geom_sum_one_add_eq_add_choose_mul_add_sq_mul`.
* `Commute.pow_dvd_add_pow_sub_sum`: `x ^ n` divides
  `(x + y) ^ m - ∑_{k < n} C(m, k) x ^ k y ^ (m - k)` when `x` and `y` commute.
* `TauCeti.sq_dvd_pow_sub`: if `q ≡ 1 + x h` modulo `h²`, then `q ^ m ≡ 1 + m x h` modulo `h²`.
* `TauCeti.pow_three_dvd_pow_sub`: if `q ≡ 1 + x h + y h²` modulo `h³`, then
  `q ^ m ≡ 1 + m x h + (m y + C(m, 2) x²) h²` modulo `h³`.
* `TauCeti.pow_three_dvd_sum_pow_mul_pow_sub`: the second-order expansion of `∑ᵢ t ^ mᵢ q ^ nᵢ`.
* `TauCeti.pow_three_dvd_sum_pow_val_mul_pow_sub`: the case `∑_{j < N} t ^ j q ^ dⱼ`, in which the
  sums of binomial coefficients of the exponents of `t` are evaluated.
-/

public section

open Finset

/-- Split the binomial expansion of two commuting elements at degree `n` in `x`, factoring
`x ^ n` from the remaining terms. When `n > m`, the extra binomial coefficients vanish. -/
theorem Commute.add_pow_eq_sum_add_pow_mul {R : Type*} [Semiring R] {x y : R} (h : Commute x y)
    (n m : ℕ) :
    (x + y) ^ m = (∑ k ∈ range n, x ^ k * y ^ (m - k) * (m.choose k : R)) +
      x ^ n * ∑ k ∈ Ico n (m + 1), x ^ (k - n) * y ^ (m - k) * (m.choose k : R) := by
  rw [h.add_pow]
  simp_rw [mul_assoc]
  exact TauCeti.sum_range_pow_mul_eq_sum_add_pow_mul
    (c := fun i ↦ y ^ (m - i) * (m.choose i : R)) fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (mem_Ico.mp hi).1, Nat.cast_zero, mul_zero]

/-- **The truncated binomial expansion**: if `x` and `y` commute in a ring, then `x ^ n` divides the
difference of `(x + y) ^ m` and the terms of its binomial expansion of degree less than `n`
in `x`. -/
theorem Commute.pow_dvd_add_pow_sub_sum {R : Type*} [Ring R] {x y : R} (h : Commute x y)
    (n m : ℕ) :
    x ^ n ∣ (x + y) ^ m - ∑ k ∈ range n, x ^ k * y ^ (m - k) * (m.choose k : R) := by
  rw [h.add_pow_eq_sum_add_pow_mul n m, add_sub_cancel_left]
  exact dvd_mul_right _ _

namespace TauCeti

/-- The second-order binomial expansion of `(1 + x) ^ r` in any semiring:
`(1 + x) ^ r = 1 + r * x + x ^ 2 * ∑_{2 ≤ i ≤ r} C(r, i) x ^ (i - 2)`. -/
theorem one_add_pow_eq_one_add_mul_add_sq_mul {A : Type*} [Semiring A] (x : A) (r : ℕ) :
    (1 + x) ^ r = 1 + (r : A) * x +
      x ^ 2 * ∑ i ∈ Ico 2 (r + 1), (r.choose i : A) * x ^ (i - 2) := by
  rw [add_comm 1 x, (Commute.one_right x).add_pow_eq_sum_add_pow_mul 2 r, sum_range_succ,
    sum_range_one]
  simp only [one_pow, mul_one, Nat.cast_comm, Nat.choose_zero_right, Nat.choose_one_right,
    pow_zero, pow_one, Nat.cast_one]

/-- The binomial expansion of `(1 + n ^ (j + 1) y) ^ n` with the factor `n ^ (j + 2)` of every
nonconstant term pulled out: `(1 + n ^ (j + 1) y) ^ n = 1 + n ^ (j + 2) B` with
`B = y + ∑_{i < n - 1} C(n, i + 2) n ^ (i (j + 1) + j) y ^ (i + 2)`. For power series, the bracket
`B` has the shape of `PowerSeries.coeff_mem_of_coeff_add_sum_C_mul_pow_mem`. -/
theorem one_add_pow_mul_pow_eq {A : Type*} [Semiring A] (n j : ℕ) (y : A) :
    (1 + (n : A) ^ (j + 1) * y) ^ n = 1 + (n : A) ^ (j + 2) *
      (y + ∑ i ∈ range (n - 1), ((n.choose (i + 2) * n ^ (i * (j + 1) + j) : ℕ) : A) *
        y ^ (i + 2)) := by
  rw [one_add_pow_eq_one_add_mul_add_sq_mul, sum_Ico_eq_sum_range, show n + 1 - 2 = n - 1 by omega,
    add_assoc, mul_add, mul_sum, mul_sum]
  congr 1
  refine congrArg₂ (· + ·) (by rw [← mul_assoc, ← pow_succ']) (sum_congr rfl fun i _ ↦ ?_)
  -- the natural-number casts act as scalars, so both sides are natural multiples of a power of `y`
  simp only [← nsmul_eq_mul, ← Nat.cast_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← pow_add, add_tsub_cancel_left]
  rw [add_comm 2 i]
  congr 1
  ring

/-- The `k`-th order truncation of the geometric sum `∑_{j < r} (1 + x) ^ j` in any semiring:
`∑_{j < r} (1 + x) ^ j = ∑_{i < k} C(r, i + 1) x ^ i + x ^ k ∑_{k ≤ i < r} C(r, i + 1) x ^ (i - k)`.
-/
theorem geom_sum_one_add_eq_sum_add_pow_mul {A : Type*} [Semiring A] (x : A) (r k : ℕ) :
    ∑ j ∈ range r, (1 + x) ^ j = (∑ i ∈ range k, (r.choose (i + 1) : A) * x ^ i) +
      x ^ k * ∑ i ∈ Ico k r, (r.choose (i + 1) : A) * x ^ (i - k) := by
  -- Pad the tail to the common upper bound r before summing over j.
  have hterm (j : ℕ) (hj : j ∈ range r) :
      (1 + x) ^ j = (∑ i ∈ range k, x ^ i * (j.choose i : A)) +
        x ^ k * ∑ i ∈ Ico k r, x ^ (i - k) * (j.choose i : A) := by
    rw [add_comm 1 x, (Commute.one_right x).add_pow_eq_sum_add_pow_mul k j]
    simp only [one_pow, mul_one]
    congr 2
    refine sum_subset (Ico_subset_Ico_right (mem_range.mp hj)) fun i hi hni ↦ ?_
    rw [mem_Ico] at hi hni
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
  congr 1 <;> rw [sum_comm] <;>
    simp_rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose_right, Nat.cast_comm]

/-- The second-order expansion of the geometric sum `∑_{j < r} (1 + x) ^ j` in any semiring:
`∑_{j < r} (1 + x) ^ j = r + C(r, 2) * x + x ^ 2 * ∑_{2 ≤ i < r} C(r, i + 1) x ^ (i - 2)`. -/
theorem geom_sum_one_add_eq_add_choose_mul_add_sq_mul {A : Type*} [Semiring A] (x : A) (r : ℕ) :
    ∑ j ∈ range r, (1 + x) ^ j = (r : A) + (r.choose 2 : A) * x +
      x ^ 2 * ∑ i ∈ Ico 2 r, (r.choose (i + 1) : A) * x ^ (i - 2) := by
  have h := geom_sum_one_add_eq_sum_add_pow_mul x r 2
  rw [sum_range_succ, sum_range_one, Nat.choose_one_right, pow_zero, pow_one, mul_one] at h
  exact h

/-- **The first-order expansion of a power**: in a commutative ring, if `q ≡ 1 + x h` modulo `h²`,
then `q ^ m ≡ 1 + m x h` modulo `h²`. -/
theorem sq_dvd_pow_sub {R : Type*} [CommRing R] {h q x : R} (hq : h ^ 2 ∣ q - (1 + x * h))
    (m : ℕ) : h ^ 2 ∣ q ^ m - (1 + m * x * h) := by
  obtain ⟨r, hr⟩ := hq.trans (sub_dvd_pow_sub_pow q (1 + x * h) m)
  exact ⟨r + x ^ 2 * ∑ i ∈ Ico 2 (m + 1), (m.choose i : R) * (x * h) ^ (i - 2), by
    linear_combination hr + one_add_pow_eq_one_add_mul_add_sq_mul (x * h) m⟩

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
