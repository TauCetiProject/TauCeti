/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Class
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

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

The recurrence comes from inclusion and exclusion over the subsets of `{k, 2k, …}`. The
permutations of `Fin (a + b)` with descents in `T ∪ {a}`, for `T ⊆ {0, …, a - 1}`, number
`C(a + b, a) α_a(T)` (`TauCeti.alphaDescent_add_insert`). Sorting the subsets `U` of
`{k, 2k, …, Nk}` by their largest element therefore turns the vanishing signed sum
`∑_U (-1)^|U| α_(kN)(U)` into the recurrence, which is the coefficientwise form of the product
formula.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.1, pp. 55–56,
  equation (1.59).
* R. P. Stanley, *A survey of alternating permutations*, Contemporary Mathematics 531 (2010),
  §1, equation (1.6) and the inclusion–exclusion argument after it.
-/

public section

open Finset PowerSeries

namespace TauCeti

variable {k : ℕ}

/-- The multiples of `k` in `{1, …, kn - 1}` are `k, 2k, …, (n - 1)k`. -/
private theorem filter_dvd_Icc_eq_image (hk : k ≠ 0) (n : ℕ) :
    {s ∈ Icc 1 (k * n - 1) | k ∣ s} = (Ico 1 n).image (k * ·) := by
  ext s
  simp only [mem_filter, mem_Icc, mem_image, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, m, rfl⟩
    exact ⟨m, ⟨Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h1),
      Nat.lt_of_mul_lt_mul_left (a := k) (by omega)⟩, rfl⟩
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    have : k * m < k * n := (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hk)).2 h2
    exact ⟨⟨Nat.mul_pos (Nat.pos_of_ne_zero hk) h1, by omega⟩, dvd_mul_right k m⟩

private theorem image_Ico_succ_succ (n : ℕ) :
    (Ico 1 (n + 2)).image (k * ·) = insert (k * (n + 1)) ((Ico 1 (n + 1)).image (k * ·)) := by
  rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), image_insert]

private theorem mul_notMem_image_Ico (hk : k ≠ 0) (n : ℕ) :
    k * n ∉ (Ico 1 n).image (k * ·) := by
  simp [mul_right_inj' hk]

/-- A sum over the subsets of `{k, 2k, …, mk}`, sorted by their largest element. -/
private theorem sum_powerset_image_Ico {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M)
    (hk : k ≠ 0) (m : ℕ) :
    ∑ U ∈ ((Ico 1 (m + 1)).image (k * ·)).powerset, f U =
      f ∅ + ∑ n ∈ Ico 1 (m + 1), ∑ T ∈ ((Ico 1 n).image (k * ·)).powerset,
        f (insert (k * n) T) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [image_Ico_succ_succ, sum_powerset_insert (mul_notMem_image_Ico hk _), ih,
      sum_Ico_succ_top (show 1 ≤ m + 1 by omega), add_assoc]

/-- **The recurrence for periodic descent classes**: for `k, N ≥ 1`,
`∑_(n ≤ N) (-1)^n C(kN, kn) β_(kn)({k, 2k, …} ∩ {1, …, kn - 1}) = 0`. With the term `n = 0`, which
is `1`, it determines all the numbers `β_(kn)({k, 2k, …} ∩ {1, …, kn - 1})`. -/
theorem sum_neg_one_pow_mul_choose_mul_betaDescent {N : ℕ} (hk : k ≠ 0) (hN : N ≠ 0) :
    ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * (k * N).choose (k * n) *
      betaDescent (k * n) {s ∈ Icc 1 (k * n - 1) | k ∣ s} = 0 := by
  simp only [filter_dvd_Icc_eq_image hk]
  -- The signed sum of `α_(kN)(U)` over the subsets `U` of `{k, 2k, …, Nk}` vanishes, because
  -- adding or removing `Nk`, which is never a descent, changes the sign and not `α_(kN)(U)`.
  set f : Finset ℕ → ℤ := fun U ↦ (-1) ^ #U * alphaDescent (k * N) U with hf
  have hzero : ∑ U ∈ ((Ico 1 (N + 1)).image (k * ·)).powerset, f U = 0 := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [image_Ico_succ_succ, sum_powerset_insert (mul_notMem_image_Ico hk _), ← sum_add_distrib]
    refine sum_eq_zero fun U hU ↦ ?_
    have hnot : k * (M + 1) ∉ U := fun h ↦ mul_notMem_image_Ico hk _ (mem_powerset.1 hU h)
    simp only [hf, card_insert_of_notMem hnot, pow_succ,
      alphaDescent_insert_of_notMem_Icc (show k * (M + 1) ∉ Icc 1 (k * (M + 1) - 1) by
        simp only [mem_Icc]; omega)]
    ring
  -- Sorting the subsets by their largest element `nk` gives the terms of the recurrence.
  rw [sum_powerset_image_Ico f hk N] at hzero
  rw [sum_range_eq_add_Ico _ (Nat.succ_pos N), ← hzero]
  congr 1
  · simp [hf]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn1, hnN⟩ := mem_Ico.1 hn
  have hle : k * n ≤ k * N := Nat.mul_le_mul_left k (by omega)
  rw [natCast_betaDescent_eq_sum_alphaDescent, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTP := mem_powerset.1 hT
  have hnot : k * n ∉ T := fun h ↦ mul_notMem_image_Ico hk n (hTP h)
  have hTr : T ⊆ range (k * n) := fun t ht ↦ by
    obtain ⟨m, hm, rfl⟩ := mem_image.1 (hTP ht)
    exact mem_range.2 ((Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hk)).2 (mem_Ico.1 hm).2)
  have hcard := card_sdiff_add_card_eq_card hTP
  rw [card_image_of_injective _ (mul_right_injective₀ hk), Nat.card_Ico] at hcard
  have hα : alphaDescent (k * N) (insert (k * n) T) =
      (k * N).choose (k * n) * alphaDescent (k * n) T := by
    simpa [Nat.add_sub_cancel' hle] using alphaDescent_add_insert (b := k * N - k * n) hTr
  have hpow : (-1 : ℤ) ^ n = (-1) ^ (#((Ico 1 n).image (k * ·) \ T) + #T + 1) := by
    congr 1
    omega
  have hsq : ((-1 : ℤ) ^ #((Ico 1 n).image (k * ·) \ T)) *
      (-1) ^ #((Ico 1 n).image (k * ·) \ T) = 1 := by
    rw [← mul_pow]
    simp
  simp only [hf, card_insert_of_notMem hnot, hα, hpow]
  push_cast
  linear_combination (-(-1 : ℤ) ^ #T * (k * N).choose (k * n) * alphaDescent (k * n) T) * hsq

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

/-- A sum over the pairs `(i, l)` with `i + l = kN` whose terms vanish unless `k ∣ i` is a sum over
the pairs `(kn, km)` with `n + m = N`. -/
private theorem sum_antidiagonal_mul_eq {M : Type*} [AddCommMonoid M] (hk : k ≠ 0) (N : ℕ)
    (g : ℕ × ℕ → M) (hg : ∀ p ∈ antidiagonal (k * N), ¬ k ∣ p.1 → g p = 0) :
    ∑ p ∈ antidiagonal (k * N), g p = ∑ p ∈ antidiagonal N, g (k * p.1, k * p.2) := by
  have hsub : (antidiagonal N).image (fun p ↦ (k * p.1, k * p.2)) ⊆ antidiagonal (k * N) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    rw [mem_antidiagonal] at hq ⊢
    rw [← mul_add, hq]
  rw [← sum_subset hsub ?_, sum_image ?_]
  · intro p _ q _ h
    simp only [Prod.mk.injEq, mul_right_inj' hk] at h
    exact Prod.ext h.1 h.2
  · intro p hp hpn
    by_cases h1 : k ∣ p.1
    · have h2 : k ∣ p.2 :=
        (Nat.dvd_add_right h1).1 (by rw [mem_antidiagonal.1 hp]; exact dvd_mul_right k N)
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      refine absurd (mem_image.2 ⟨(a, b), ?_, ?_⟩) hpn
      · rw [mem_antidiagonal] at hp ⊢
        rw [ha, hb, ← mul_add] at hp
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hp
      · exact Prod.ext ha.symm hb.symm
    · exact hg p hp h1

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
    rw [sum_antidiagonal_mul_eq hk N _ fun p _ h1 ↦ by simp [h1]]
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
