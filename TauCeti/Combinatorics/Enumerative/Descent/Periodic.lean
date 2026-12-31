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
import TauCeti.Data.Nat.RoundUp

/-!
# Periodic descent classes

Fix `k ≥ 1`, and let `β_n` be the number of permutations of `Fin n` whose descent positions, counted
from `1`, are the multiples of `k` in `{1, …, n - 1}`. For `k = 1` this counts the reversal alone,
and for `k = 2` it counts the reverse alternating permutations. The numbers `β_n` satisfy a
recurrence over all lengths `n`. With the signs `(-1)^⌊(n-1)/k⌋`, their exponential generating
function over `n ≥ 1` is `(e^x - 1) (∑_n x^(kn) / (kn)!)⁻¹`.

For lengths divisible by `k` no such signs are needed: the exponential generating function of the
numbers `β_(kn) = β_(kn)({k, 2k, …} ∩ {1, …, kn - 1})` is the reciprocal of
`∑_n (-1)^n x^(kn) / (kn)!`, which is `cos x` for `k = 2` and `e^(-x)` for `k = 1`. For `k = 2`
these are the secant numbers.

## Main results

* `TauCeti.sum_neg_one_pow_div_mul_choose_mul_betaDescent`: for `k, n ≥ 1`,
  `∑_(j ≥ 0, k j < n) (-1)^⌊(n - k j - 1)/k⌋ C(n, kj) β_(n-kj) = 1`.
* `TauCeti.egf_neg_one_pow_div_mul_betaDescent_mul_egf`: over every `ℚ`-algebra,
  `(∑_(n ≥ 1) (-1)^⌊(n-1)/k⌋ β_n x^n / n!) · (∑_n x^(kn) / (kn)!) = e^x - 1`, with the quotient
  form over a field in `TauCeti.egf_neg_one_pow_div_mul_betaDescent`.
* `TauCeti.sum_neg_one_pow_mul_choose_mul_betaDescent`: for `k, N ≥ 1`,
  `∑_(n ≤ N) (-1)^n C(kN, kn) β_(kn)({k, 2k, …} ∩ {1, …, kn - 1}) = 0`.
* `TauCeti.egf_betaDescent_mul_egf_neg_one_pow`: over every `ℚ`-algebra,
  `(∑_n β_(kn)({k, 2k, …} ∩ {1, …, kn - 1}) x^(kn) / (kn)!) · (∑_n (-1)^n x^(kn) / (kn)!) = 1`.
* `TauCeti.betaDescent_filter_dvd_eq_sum`: for every `n ≥ 1`, the number
  `β_n({k, 2k, …} ∩ {1, …, n - 1})` as a signed sum over the multiples `j < n` of `k` of
  `C(n, j) β_j({k, 2k, …} ∩ {1, …, j - 1})`.

## Implementation notes

The recurrence and the signed generating function for every length are the case `q = 1` of the
identities for the count by inversions in
`TauCeti.Combinatorics.Enumerative.Descent.Periodic.Inversions`, whose sources are listed there.
The recurrence for lengths divisible by `k` is the case of length `kN` of the one for every length,
and is the coefficientwise form of the reciprocal formula.

## References

* `TauCeti.betaDescent_filter_dvd_eq_sum` generalizes `periodicAltSum_eq` in
  `EnumerativeCombinatorics/Permutation/EulerNumber.lean` of AxiomMath/EnumerativeCombinatorics by
  Colin Defant (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, from the bounds
  `m = kM ≤ n` to all `1 ≤ m ≤ n + 1`; the induction on the bound is the one used there.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.1, pp. 55–56,
  equation (1.59), and §3.19, Proposition 3.19.4.
* R. P. Stanley, *A survey of alternating permutations*, Contemporary Mathematics 531 (2010),
  §1, equation (1.6).
-/

public section

open Finset PowerSeries

namespace TauCeti

variable {k : ℕ}

/-- **Periodic descent classes counted by size**: for `k, n ≥ 1`,
`∑_(j ≥ 0, k j < n) (-1)^⌊(n - k j - 1)/k⌋ (n choose k j) β_(n-kj) = 1`, where `β_m` is the number
of permutations of `Fin m` whose descent positions, counted from `1`, are the multiples of `k` in
`{1, …, m - 1}`. -/
theorem sum_neg_one_pow_div_mul_choose_mul_betaDescent {n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ range n with k * j < n, (-1 : ℤ) ^ ((n - k * j - 1) / k) * n.choose (k * j) *
      betaDescent (n - k * j) {i ∈ Icc 1 (n - k * j - 1) | k ∣ i} = 1 := by
  simpa using sum_gaussianBinomial_aeval_periodicDescentPoly (1 : ℤ) hk hn

/-- **The signed exponential generating function of the periodic descent classes**: over every
`ℚ`-algebra,
`(∑_(n ≥ 1) (-1)^⌊(n-1)/k⌋ β_n xⁿ/n!) (∑_(n ≥ 0) x^(kn)/(kn)!) = e^x - 1`, where `β_n` is the
number of permutations of `Fin n` whose descent positions, counted from `1`, are the multiples of
`k` in `{1, …, n - 1}`. For `k = 0` the second series is `1`. -/
theorem egf_neg_one_pow_div_mul_betaDescent_mul_egf (A : Type*) [Ring A] [Algebra ℚ A] (k : ℕ) :
    egf (fun n ↦ if n = 0 then (0 : A) else (-1) ^ ((n - 1) / k) *
        betaDescent n {i ∈ Icc 1 (n - 1) | k ∣ i}) * egf (fun n ↦ if k ∣ n then (1 : A) else 0) =
      PowerSeries.exp A - 1 := by
  -- Over `ℚ` this is the case `q = 1` of the identity for a general `q`.
  have h : egf (fun n ↦ if n = 0 then (0 : ℚ) else (-1) ^ ((n - 1) / k) *
        betaDescent n {i ∈ Icc 1 (n - 1) | k ∣ i}) * egf (fun n ↦ if k ∣ n then (1 : ℚ) else 0) =
      PowerSeries.exp ℚ - 1 := by
    have h := mk_aeval_periodicDescentPoly_div_qFactorial (K := ℚ) (q := 1)
      (fun n ↦ by simpa using n.factorial_ne_zero) k
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at h
    simp only [qFactorial_base_one, aeval_one_periodicDescentPoly] at h
    have hexp : PowerSeries.exp ℚ - 1 =
        PowerSeries.mk fun n ↦ if n = 0 then (0 : ℚ) else (n.factorial : ℚ)⁻¹ := by
      ext n
      cases n <;> simp [PowerSeries.coeff_exp, PowerSeries.coeff_one]
    have hegf (a : ℕ → ℚ) : egf a = PowerSeries.mk fun n ↦ a n / n.factorial := by
      ext n
      simp [div_eq_inv_mul]
    simpa only [hexp, hegf, ite_div, zero_div, one_div] using h
  simpa [apply_ite (algebraMap ℚ A)] using
    congrArg (PowerSeries.map (algebraMap ℚ A)) h

/-- The identity `TauCeti.egf_neg_one_pow_div_mul_betaDescent_mul_egf` over a field, solved for the
signed generating function of the periodic descent classes:
`∑_(n ≥ 1) (-1)^⌊(n-1)/k⌋ β_n xⁿ/n! = (e^x - 1) (∑_(n ≥ 0) x^(kn)/(kn)!)⁻¹`. -/
theorem egf_neg_one_pow_div_mul_betaDescent {K : Type*} [Field K] [Algebra ℚ K] (k : ℕ) :
    egf (fun n ↦ if n = 0 then (0 : K) else (-1) ^ ((n - 1) / k) *
        betaDescent n {i ∈ Icc 1 (n - 1) | k ∣ i}) =
      (PowerSeries.exp K - 1) * (egf fun n ↦ if k ∣ n then (1 : K) else 0)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  exact egf_neg_one_pow_div_mul_betaDescent_mul_egf K k

/-- **The recurrence for periodic descent classes of length divisible by `k`**: for `k, N ≥ 1`,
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
      rw [mul_comm, Nat.mul_sub_one_div hk', Nat.add_sub_cancel]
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

/-- **Periodic descent classes of every length**: for `1 ≤ m ≤ n + 1`, the permutations of `Fin n`
whose descent positions, counted from `1`, are the multiples of `k` in `{1, …, m - 1}` number
`∑_(j < m, k ∣ j) (-1)^⌊(m - 1 - j)/k⌋ C(n, j) β_j({k, 2k, …} ∩ {1, …, j - 1})`. For `m = n` this
gives `β_n({k, 2k, …} ∩ {1, …, n - 1})` for every `n ≥ 1` from its values at the multiples of
`k`. For `m = n + 1`, `n ≥ 1` and `k ∣ n` the left side is `0`, because `n` is not a descent
position. -/
theorem betaDescent_filter_dvd_eq_sum {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) :
    (betaDescent n {s ∈ Icc 1 (m - 1) | k ∣ s} : ℤ) =
      ∑ j ∈ range m with k ∣ j, (-1 : ℤ) ^ ((m - 1 - j) / k) * n.choose j *
        betaDescent j {s ∈ Icc 1 (j - 1) | k ∣ s} := by
  induction m, hm using Nat.le_induction with
  | base => simp [filter_singleton]
  | succ m hm ih =>
    rw [Nat.add_sub_cancel, range_add_one, filter_insert, ← insert_Icc_sub_one_right_eq_Icc hm,
      filter_insert]
    -- Passing from `m - 1 - j` to `m - j` changes the sign exactly when `k` divides `m`.
    have hstep {j : ℕ} (hj : j ∈ ({j ∈ range m | k ∣ j} : Finset ℕ)) :
        m - j = m - 1 - j + 1 ∧ (k ∣ m - 1 - j + 1 ↔ k ∣ m) := by
      obtain ⟨hjm, hkj⟩ := mem_filter.1 hj
      have hjm := mem_range.1 hjm
      have h : m - j = m - 1 - j + 1 := by omega
      exact ⟨h, by rw [← h, Nat.dvd_sub_iff_left hjm.le hkj]⟩
    split_ifs with hkm
    · have h := congrArg (Nat.cast : ℕ → ℤ) <| betaDescent_add_insert_add_betaDescent (a := m)
        (b := n - m) (S := {s ∈ Icc 1 (m - 1) | k ∣ s}) fun s hs ↦ by
          have := mem_Icc.1 (mem_filter.1 hs).1
          exact mem_range.2 (by omega)
      rw [Nat.add_sub_cancel' (by omega), Nat.cast_add, Nat.cast_mul] at h
      rw [ih (by omega)] at h
      rw [sum_insert (by simp), eq_sub_of_add_eq h, sub_eq_add_neg, ← sum_neg_distrib]
      simp only [Nat.sub_self, Nat.zero_div, pow_zero, one_mul]
      refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
      rw [(hstep hj).1, Nat.succ_div_of_dvd ((hstep hj).2.2 hkm), pow_succ]
      ring
    · rw [ih (by omega)]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [(hstep hj).1, Nat.succ_div_of_not_dvd (mt (hstep hj).2.1 hkm)]

end TauCeti
