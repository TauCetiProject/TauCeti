/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import TauCeti.NumberTheory.Chebyshev.PowerTail

/-!
# Smoothed sums over primes and prime powers

The weight `min(1, y/n)` gives an `O(√y)` contribution from proper prime powers, uniformly in
any truncation. On primes the same weight, multiplied by `log p`, has squared sum `O(y log y)`.
Together these bound the diagonal and the proper-prime-power terms in quadratic twist averages.
-/

public section

open Finset Real Set MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- Integral of the inverse-square kernel for one term of the smoothed Mangoldt sum. -/
private lemma vonMangoldt_mul_min_div_eq_integral (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Λ n * min 1 (y / n) =
      ∫ t in Ioi y, (Ioi (n : ℝ)).indicator (fun t : ℝ ↦ y * Λ n * t ^ (-2 : ℝ)) t := by
  have hm : 0 < max y (n : ℝ) := hy.trans_le (le_max_left _ _)
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hm]
  norm_num [Real.rpow_neg_one]
  rcases le_total (n : ℝ) y with h | h
  · rw [max_eq_left h]
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with h0 | h0
    · have : n = 0 := by exact_mod_cast h0.symm
      simp [this]
    rw [min_eq_left ((le_div_iff₀ h0).2 (by simpa using h))]
    field_simp
  · rw [max_eq_right h, min_eq_right ((div_le_one (hy.trans_le h)).2 h)]
    ring

/-- Proper prime powers have total smoothed von Mangoldt weight `O(√y)`, uniformly in the
finite carrier. -/
theorem exists_sum_nonprime_vonMangoldt_mul_min_div_le :
    ∃ C > (0 : ℝ), ∀ (S : Finset ℕ) {y : ℝ}, 0 < y →
      ∑ n ∈ S.filter (fun n ↦ ¬n.Prime), Λ n * min 1 (y / n) ≤ C * √y := by
  classical
  obtain ⟨A, hA⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨2 * (|A| + 1), by positivity, fun S y hy ↦ ?_⟩
  let T := S.filter (fun n ↦ ¬n.Prime ∧ n ≠ 0)
  have hfi (n : ℕ) : IntegrableOn ((Ioi (n : ℝ)).indicator (fun t : ℝ ↦ y * Λ n * t ^ (-2 : ℝ)))
      (Ioi y) :=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) hy).const_mul _).indicator measurableSet_Ioi
  calc
    _ = ∫ t in Ioi y, ∑ n ∈ T,
        (Ioi (n : ℝ)).indicator (fun t : ℝ ↦ y * Λ n * t ^ (-2 : ℝ)) t := by
      rw [integral_finsetSum _ (fun n _ ↦ hfi n)]
      simp_rw [← vonMangoldt_mul_min_div_eq_integral _ hy]
      have hT : T = (S.filter (fun n ↦ ¬n.Prime)).filter (fun n ↦ n ≠ 0) :=
        (Finset.filter_filter _ _ _).symm
      rw [hT]
      exact (Finset.sum_filter_of_ne (p := fun n ↦ n ≠ 0)
        fun n _ hn h0 ↦ hn (by simp [h0])).symm
    _ ≤ ∫ t in Ioi y, (y * (|A| + 1)) * t ^ (-(3 / 2) : ℝ) := by
      refine setIntegral_mono_on (integrable_finsetSum _ fun n _ ↦ hfi n)
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hy).const_mul _) measurableSet_Ioi ?_
      intro t ht
      have ht0 : 0 < t := hy.trans ht
      have heq : ∑ n ∈ T, (Ioi (n : ℝ)).indicator (fun u : ℝ ↦ y * Λ n * u ^ (-2 : ℝ)) t =
          (y * t ^ (-2 : ℝ)) * ∑ n ∈ T.filter (fun n : ℕ ↦ (n : ℝ) < t), Λ n := by
        rw [Finset.mul_sum, Finset.sum_filter (s := T)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_Ioi]
        split_ifs <;> ring
      rw [heq]
      calc
        _ ≤ (y * t ^ (-2 : ℝ)) * (ψ t - θ t) := by
          gcongr
          -- `T` excludes zero, so all its indices lie in the positive Chebyshev carrier.
          have htT : ∀ n ∈ T, n ≠ 0 := fun n hn ↦ (Finset.mem_filter.mp hn).2.2
          rw [psi_sub_theta_eq_sum_not_prime]
          exact Finset.sum_le_sum_of_subset_of_nonneg (by
            intro n hn
            obtain ⟨hnT, hnt⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
              ⟨Nat.pos_of_ne_zero (htT n hnT), Nat.le_floor hnt.le⟩,
              (Finset.mem_filter.mp hnT).2.1⟩) (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ (y * t ^ (-2 : ℝ)) * ((|A| + 1) * √t) := by
          gcongr
          exact (hA t).trans (by gcongr; linarith [le_abs_self A])
        _ = _ := by
          rw [sqrt_eq_rpow, mul_mul_mul_comm, ← Real.rpow_add ht0]
          norm_num
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hy, sqrt_eq_rpow]
      have hpow : y * y ^ (-(1 / 2) : ℝ) = y ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one y]
        rw [← Real.rpow_add hy]
        norm_num
      have hexp : -(3 / 2 : ℝ) + 1 = -(1 / 2) := by norm_num
      rw [hexp, ← hpow]
      ring

/-- A single prime's smoothed logarithmic weight is at most `log y + 1` for `y ≥ 1`. -/
theorem log_mul_min_div_le {p : ℕ} {y : ℝ} (hy : 1 ≤ y) :
    log p * min 1 (y / p) ≤ log y + 1 := by
  rcases le_or_gt (p : ℝ) y with h | h
  · by_cases hp : p = 0
    · simp only [hp, Nat.cast_zero, log_zero, zero_mul]
      linarith [log_nonneg hy]
    calc
      _ ≤ log p := mul_le_of_le_one_right (log_natCast_nonneg p) (min_le_left _ _)
      _ ≤ log y := log_le_log (by positivity) h
      _ ≤ _ := by linarith
  · have hy0 : 0 < y := zero_lt_one.trans_le hy
    have hp0 : 0 < (p : ℝ) := hy0.trans h
    have hlog := log_le_sub_one_of_pos (div_pos hp0 hy0)
    rw [log_div hp0.ne' hy0.ne'] at hlog
    calc
      _ ≤ log p * (y / p) := mul_le_mul_of_nonneg_left (min_le_right _ _) (log_natCast_nonneg p)
      _ ≤ (log y + (p / y - 1)) * (y / p) := by gcongr; linarith
      _ ≤ log y + 1 := by
        have hle : y / p ≤ 1 := (div_le_one hp0).2 h.le
        have he : (p / y - 1) * (y / p) = 1 - y / p := by field_simp
        rw [add_mul, he]
        linarith [mul_le_of_le_one_right (log_nonneg hy) hle, div_nonneg hy0.le hp0.le]

/-- The sum of squared smoothed logarithmic weights over any finite set of primes is
`O(y log y)`, with an absolute constant independent of the truncation. -/
theorem sum_prime_sq_log_mul_min_div_le {S : Finset ℕ} {y : ℝ} (hy : 1 ≤ y)
    (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (log p * min 1 (y / p)) ^ 2 ≤ log 4 * y * (4 * log y + 6) := by
  have hy0 : 0 < y := by positivity
  have hlogy : 0 ≤ log y := log_nonneg hy
  rw [← sum_filter_add_sum_filter_not S (fun p : ℕ ↦ (p : ℝ) ≤ y)]
  have hlo : ∑ p ∈ S.filter (fun p : ℕ ↦ (p : ℝ) ≤ y), (log p * min 1 (y / p)) ^ 2 ≤
      log y * (log 4 * y) := by
    calc
      _ ≤ ∑ p ∈ S.filter (fun p : ℕ ↦ (p : ℝ) ≤ y), log y * log p := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have ⟨hpS, hpy⟩ := Finset.mem_filter.mp hp
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hS p hpS).pos
        rw [min_eq_left ((le_div_iff₀ hp0).2 (by simpa using hpy)), mul_one, sq]
        exact mul_le_mul_of_nonneg_right (log_le_log hp0 hpy) (log_natCast_nonneg p)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Nat.primesLE ⌊y⌋₊) ?_
          (fun _ _ _ ↦ log_natCast_nonneg _)).trans ?_
        · intro p hp
          exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (Finset.mem_filter.mp hp).2,
            hS p (Finset.mem_filter.mp hp).1⟩
        · rw [← theta_eq_sum_primesLE]
          exact theta_le_log4_mul_x hy0.le
  have hhi := tail hy hS
  linarith
where
  /-- For `p > y`, trade one logarithm for a half power of `p/y` before summing. -/
  tail {S : Finset ℕ} {y : ℝ} (hy : 1 ≤ y) (hS : ∀ p ∈ S, p.Prime) :
      ∑ p ∈ S.filter (fun p : ℕ ↦ ¬(p : ℝ) ≤ y), (log p * min 1 (y / p)) ^ 2 ≤
        3 * log 4 * y * (log y + 2) := by
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    have hlogy : 0 ≤ log y := log_nonneg hy
    let T := S.filter (fun p : ℕ ↦ ¬(p : ℝ) ≤ y)
    have htail := TauCeti.sum_prime_log_mul_rpow_le (P := T) (s := 3 / 2) hy0 (by norm_num)
      (fun p hp ↦ hS p (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ (lt_of_not_ge (Finset.mem_filter.mp hp).2).le)
    calc
      _ ≤ ∑ p ∈ T, ((log y + 2) * y ^ (3 / 2 : ℝ)) * (log p * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpy := lt_of_not_ge (Finset.mem_filter.mp hp).2
        have hp0 := hy0.trans hpy
        have hx : 0 < (p : ℝ) / y := div_pos hp0 hy0
        have hs : 1 ≤ ((p : ℝ) / y) ^ (1 / 2 : ℝ) :=
          one_le_rpow ((one_le_div hy0).2 hpy.le) (by norm_num)
        have hlog := log_le_rpow_div hx.le (ε := 1 / 2) (by norm_num)
        rw [log_div hp0.ne' hy0.ne'] at hlog
        have hb : log p ≤ (log y + 2) * ((p : ℝ) / y) ^ (1 / 2 : ℝ) := by
          nlinarith [mul_nonneg hlogy (sub_nonneg.mpr hs)]
        have hsm : min 1 (y / p) = y / p := min_eq_right ((div_le_one hp0).2 hpy.le)
        rw [hsm]
        calc
          _ = log p * log p * (y / p) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
          _ ≤ log p * ((log y + 2) * ((p : ℝ) / y) ^ (1 / 2 : ℝ)) * (y / p) ^ (2 : ℝ) := by gcongr
          _ = _ := by
            rw [Real.div_rpow hp0.le hy0.le, Real.div_rpow hy0.le hp0.le]
            have hy' : y ^ (2 : ℝ) / y ^ (1 / 2 : ℝ) = y ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_sub hy0]; norm_num
            have hp' : (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ (2 : ℝ) =
                (p : ℝ) ^ (-(3 / 2) : ℝ) := by
              rw [← Real.rpow_sub hp0]; norm_num
            rw [← hy', ← hp']
            ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_
        norm_num
        have hpow : y ^ (3 / 2 : ℝ) * y ^ (-(1 / 2) : ℝ) = y := by
          rw [← Real.rpow_add hy0]; norm_num
        calc
          _ = 3 * log 4 * (y ^ (3 / 2 : ℝ) * y ^ (-(1 / 2) : ℝ)) * (log y + 2) := by ring
          _ = _ := by rw [hpow]

/-- Mertens' bound on the total Mangoldt mass with weight `min(1, y/n)` and cutoff `N`. -/
theorem sum_vonMangoldt_mul_min_div_le (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ Icc 1 N, Λ n * min 1 (y / n) ≤ y * (log N + (log 4 + 4)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.Icc_eq_empty (by decide : ¬(1 : ℕ) ≤ 0), Finset.sum_empty,
      Nat.cast_zero, log_zero, zero_add]
    positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 N, y * (Λ n / n) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      calc
        _ ≤ Λ n * (y / n) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hm := Chebyshev.sum_vonMangoldt_div_le (x := N) (by exact_mod_cast hN)
      rw [Nat.floor_natCast, ← Finset.Icc_succ_left_eq_Ioc] at hm
      exact mul_le_mul_of_nonneg_left hm hy

end Chebyshev
