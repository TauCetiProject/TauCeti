/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Class
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Combinatorics.Enumerative.Descent.Periodic.Inversions

/-!
# Periodic descent classes

Fix `k ≥ 1`. The permutations of `Fin (kn)` whose descent set, counted from `1`, is exactly
`{k, 2k, …, (n - 1)k}` number `β_(kn)({k, 2k, …} ∩ {1, …, kn - 1})`. For `k = 1` this is the
reversal alone, and for `k = 2` these are the reverse alternating permutations of `Fin (2n)`,
counted by the secant numbers. Their exponential generating function is the reciprocal of
`∑_n (-1)^n x^(kn) / (kn)!`, which is `cos x` for `k = 2` and `e^(-x)` for `k = 1`.

## Main results

* `TauCeti.sum_neg_one_pow_mul_choose_mul_betaDescent`: for `k, N ≥ 1`,
  `∑_(n ≤ N) (-1)^n C(kN, kn) β_(kn)({k, 2k, …} ∩ {1, …, kn - 1}) = 0`.
* `TauCeti.egf_betaDescent_mul_egf_neg_one_pow`: over every `ℚ`-algebra,
  `(∑_n β_(kn)({k, 2k, …} ∩ {1, …, kn - 1}) x^(kn) / (kn)!) · (∑_n (-1)^n x^(kn) / (kn)!) = 1`.

## Implementation notes

The recurrence is the case of length `kN` of
`TauCeti.sum_neg_one_pow_div_mul_choose_mul_betaDescent`, which treats permutations of every length.
It is the coefficientwise form of the product formula.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.1, pp. 55–56,
  equation (1.59).
* R. P. Stanley, *A survey of alternating permutations*, Contemporary Mathematics 531 (2010),
  §1, equation (1.6).
-/

public section

open Finset PowerSeries

namespace TauCeti

variable {k : ℕ}

/-- **The recurrence for periodic descent classes**: for `k, N ≥ 1`,
`∑_(n ≤ N) (-1)^n C(kN, kn) β_(kn)({k, 2k, …} ∩ {1, …, kn - 1}) = 0`. With the term `n = 0`, which
is `1`, it determines all the numbers `β_(kn)({k, 2k, …} ∩ {1, …, kn - 1})`. -/
theorem sum_neg_one_pow_mul_choose_mul_betaDescent {N : ℕ} (hk : k ≠ 0) (hN : N ≠ 0) :
    ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * (k * N).choose (k * n) *
      betaDescent (k * n) {s ∈ Icc 1 (k * n - 1) | k ∣ s} = 0 := by
  have hk' := Nat.pos_of_ne_zero hk
  have hrange : {j ∈ range (k * N) | k * j < k * N} = range N := by
    ext j
    simp only [mem_filter, mem_range, Nat.mul_lt_mul_left hk', and_iff_right_iff_imp]
    exact fun h ↦ h.trans_le (Nat.le_mul_of_pos_left N hk')
  have h := sum_neg_one_pow_div_mul_choose_mul_betaDescent hk' (Nat.mul_pos hk' hN.pos)
  rw [hrange, ← sum_range_reflect] at h
  -- The term `n = 0` is `1`, and the term `n = m + 1` is minus the term `j = N - 1 - m` of `h`.
  rw [sum_range_succ', add_eq_zero_iff_eq_neg]
  trans -1
  · refine Eq.trans ?_ (congrArg Neg.neg h)
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmN : m + 1 ≤ N := mem_range.1 hm
    have hsub : k * N - k * (N - 1 - m) = k * (m + 1) := by
      rw [← Nat.mul_sub]
      congr 1
      omega
    have hdiv : (k * (m + 1) - 1) / k = m := by
      simpa using Nat.mul_sub_div 0 k (m + 1) (Nat.mul_pos hk' m.succ_pos)
    rw [hsub, hdiv, ← Nat.choose_symm (Nat.mul_le_mul_left k hmN), ← Nat.mul_sub,
      show N - (m + 1) = N - 1 - m by omega, pow_succ]
    ring
  · simp

/-- The recurrence `TauCeti.sum_neg_one_pow_mul_choose_mul_betaDescent` multiplied by `(-1)^N`,
in the form of a binomial convolution. -/
private theorem sum_choose_mul_betaDescent_mul_neg_one_pow {N : ℕ} (hk : k ≠ 0) (hN : N ≠ 0) :
    ∑ n ∈ range (N + 1), ((k * N).choose (k * n) *
      betaDescent (k * n) {s ∈ Icc 1 (k * n - 1) | k ∣ s} * (-1) ^ (N - n) : ℤ) = 0 := by
  rw [← mul_zero ((-1 : ℤ) ^ N), ← sum_neg_one_pow_mul_choose_mul_betaDescent hk hN, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hpow := pow_sub_mul_pow (-1 : ℤ) (Nat.lt_succ_iff.1 (mem_range.1 hn))
  have hsq : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  linear_combination ((-1 : ℤ) ^ n * (k * N).choose (k * n) *
    betaDescent (k * n) {s ∈ Icc 1 (k * n - 1) | k ∣ s}) * hpow -
    ((k * N).choose (k * n) *
    betaDescent (k * n) {s ∈ Icc 1 (k * n - 1) | k ∣ s} * (-1) ^ (N - n) : ℤ) * hsq

/-- **The exponential generating function of periodic descent classes**: over every `ℚ`-algebra,
`(∑_n β_(kn)({k, 2k, …} ∩ {1, …, kn - 1}) x^(kn) / (kn)!) · (∑_n (-1)^n x^(kn) / (kn)!) = 1`.
Both series are written as exponential generating functions of sequences supported on the
multiples of `k`. For `k = 0` both series are `1`. -/
theorem egf_betaDescent_mul_egf_neg_one_pow (A : Type*) [Ring A] [Algebra ℚ A] (k : ℕ) :
    egf (fun j ↦ if k ∣ j then (betaDescent j {s ∈ Icc 1 (j - 1) | k ∣ s} : A) else 0) *
      egf (fun j ↦ if k ∣ j then (-1 : A) ^ (j / k) else 0) = 1 := by
  rw [egf_mul_egf]
  ext j
  rw [coeff_egf, coeff_one]
  suffices h : hurwitzMul (fun j ↦ if k ∣ j then
      (betaDescent j {s ∈ Icc 1 (j - 1) | k ∣ s} : A) else 0)
      (fun j ↦ if k ∣ j then (-1 : A) ^ (j / k) else 0) j = if j = 0 then 1 else 0 by
    rw [h]
    split_ifs with hj <;> simp [hj]
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp only [hurwitzMul_def, hj, ↓reduceIte]
      refine sum_eq_zero fun x hx ↦ ?_
      simp only [zero_dvd_iff, mem_range] at hx ⊢
      split_ifs <;> simp_all
  rw [hurwitzMul_eq_sum_antidiagonal]
  by_cases hj : k ∣ j
  · obtain ⟨N, rfl⟩ := hj
    rw [Nat.sum_antidiagonal_mul hk N fun p _ h1 ↦ by simp [h1]]
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    simp only [mul_ne_zero hk hN, ↓reduceIte]
    have := congrArg (Int.cast : ℤ → A) (sum_choose_mul_betaDescent_mul_neg_one_pow hk hN)
    push_cast at this
    simpa [nsmul_eq_mul, mul_assoc] using this
  · -- If `k ∤ j`, then in each pair `(i, l)` with `i + l = j` one of `i`, `l` is not a multiple.
    simp only [show j ≠ 0 by rintro rfl; exact hj (dvd_zero k), ↓reduceIte]
    refine sum_eq_zero fun p hp ↦ ?_
    by_cases h1 : k ∣ p.1
    · have h2 : ¬ k ∣ p.2 := fun h2 ↦ hj (mem_antidiagonal.1 hp ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

end TauCeti
