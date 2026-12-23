/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Dyadic exponential sums

For `r > 0` and `c > 0`, the bilateral dyadic sum `∑_{j ∈ ℤ} 2^{rj} exp (-c 4^j t)` converges for
every `t > 0` and is at most a constant times `t^{-r/2}`
(`TauCeti.exists_summable_and_tsum_two_rpow_mul_exp_neg_le`). This is the discrete analogue of
`∫₀^∞ λ^{r-1} exp (-c λ² t) dλ = C t^{-r/2}`, at the dyadic frequencies `λ = 2^j`. It sums the
bounds `2^{rj} exp (-c 4^j t)` for `r` derivatives of the heat flow on a Littlewood–Paley block.
-/

public section

open Real

namespace TauCeti

/-- At time one, the terms of the dyadic exponential sum decay geometrically in both directions:
`2^{rk} exp (-c 4^k) ≤ B 2^{-r|k|}`. -/
private theorem exists_two_rpow_mul_exp_neg_le_mul_two_rpow_neg_abs {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) :
    ∃ B, 0 ≤ B ∧ ∀ k : ℤ, (2 : ℝ) ^ (r * k) * exp (-(c * 4 ^ k)) ≤ B * 2 ^ (-r * |(k : ℝ)|) := by
  obtain ⟨M, -, hM⟩ := exists_rpow_mul_exp_neg_mul_le hr.le hc
  refine ⟨max 1 M, by positivity, fun k ↦ ?_⟩
  rcases le_total 0 k with hk | hk
  · -- For `k ≥ 0`, write `2^{rk} = 2^{-rk} (4^k)^r` and use the bound on `x^r exp (-c x)`.
    have h4 : (2 : ℝ) ^ (r * k) = 2 ^ (-r * k) * ((4 : ℝ) ^ k) ^ r := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_intCast, ← rpow_mul zero_le_two,
        ← rpow_mul zero_le_two, ← rpow_add two_pos]
      ring_nf
    rw [abs_of_nonneg (by exact_mod_cast hk), h4, mul_assoc, mul_comm (max 1 M)]
    gcongr
    exact (hM _ (by positivity)).trans (le_max_right _ _)
  · rw [abs_of_nonpos (by exact_mod_cast hk), neg_mul_neg, mul_comm]
    gcongr
    exact (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))).trans (le_max_left _ _)

/-- **Dyadic exponential sums.** For `r > 0` and `c > 0` there is `A ≥ 0` such that, for every
`t > 0`, the series `∑_{j ∈ ℤ} 2^{rj} exp (-c 4^j t)` converges and is at most `A t^{-r/2}`. -/
theorem exists_summable_and_tsum_two_rpow_mul_exp_neg_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ A, 0 ≤ A ∧ ∀ t : ℝ, 0 < t →
      Summable (fun j : ℤ ↦ (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t)))) ∧
        ∑' j : ℤ, (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t))) ≤ A * t ^ (-(r / 2)) := by
  obtain ⟨B, hB0, hB⟩ := exists_two_rpow_mul_exp_neg_le_mul_two_rpow_neg_abs hr hc
  have hS := summable_two_rpow_neg_mul_abs hr
  refine ⟨2 ^ r * (B * ∑' m : ℤ, (2 : ℝ) ^ (-r * |(m : ℝ)|)), by positivity, fun t ht ↦ ?_⟩
  -- Choose `m` with `2^m ≤ √t < 2^{m+1}`, and shift the index by `m`.
  obtain ⟨m, hm₁, hm₂⟩ := exists_mem_Ico_zpow (sqrt_pos.2 ht) one_lt_two
  have hmt : (4 : ℝ) ^ m ≤ t := by
    calc (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      _ ≤ √t ^ 2 := by gcongr
      _ = t := sq_sqrt ht.le
  have hw : (2 : ℝ) ^ (-r * m) ≤ 2 ^ r * t ^ (-(r / 2)) := by
    calc (2 : ℝ) ^ (-r * m) = 2 ^ r * ((2 : ℝ) ^ (m + 1)) ^ (-r) := by
          rw [← rpow_intCast, ← rpow_mul zero_le_two, ← rpow_add two_pos]
          push_cast
          ring_nf
      _ ≤ 2 ^ r * √t ^ (-r) := by
          gcongr ?_ * ?_
          exact rpow_le_rpow_of_nonpos (sqrt_pos.2 ht) hm₂.le (by linarith)
      _ = 2 ^ r * t ^ (-(r / 2)) := by
          rw [sqrt_eq_rpow, ← rpow_mul ht.le]
          ring_nf
  have hle (j : ℤ) : (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t))) ≤
      2 ^ (-r * m) * (B * 2 ^ (-r * |((j + m : ℤ) : ℝ)|)) := by
    calc (2 : ℝ) ^ (r * j) * exp (-(c * (4 ^ j * t)))
        ≤ 2 ^ (r * j) * exp (-(c * 4 ^ (j + m))) := by
          rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
          gcongr
      _ = 2 ^ (-r * m) * (2 ^ (r * (j + m : ℤ)) * exp (-(c * 4 ^ (j + m)))) := by
          rw [← mul_assoc, ← rpow_add two_pos]
          push_cast
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hshift : HasSum (fun j : ℤ ↦ (2 : ℝ) ^ (-r * m) * (B * 2 ^ (-r * |((j + m : ℤ) : ℝ)|)))
      (2 ^ (-r * m) * (B * ∑' m : ℤ, (2 : ℝ) ^ (-r * |(m : ℝ)|))) :=
    (((Equiv.addRight m).hasSum_iff.2 hS.hasSum).mul_left B).mul_left _
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hshift.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hle hshift.summable).trans ?_⟩
  rw [hshift.tsum_eq]
  calc _ ≤ 2 ^ r * t ^ (-(r / 2)) * (B * ∑' m : ℤ, (2 : ℝ) ^ (-r * |(m : ℝ)|)) := by gcongr
    _ = _ := by ring

end TauCeti
