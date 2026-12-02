/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Bandit.HalvingSchedule
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Median elimination: the length of the schedule

Median elimination (Even-Dar, Mannor and Mansour) is the halving schedule that, in phase `ℓ`,
plays every surviving arm `⌈(16 c / ε_ℓ²) log (3 / δ_ℓ)⌉` times, where `ε_ℓ = (3/4)^ℓ ε / 4`,
`δ_ℓ = δ / 2 ^ (ℓ + 1)` and `c` is the variance proxy of the sub-Gaussian rewards. This file
defines these numbers of plays and bounds the length of the schedule: with `L` phases on at most
`2 ^ L` arms and `0 ≤ δ ≤ 1`, the schedule ends by round
`(256 c 2 ^ L / ε²) (9 log (3 / δ) + 81 log 2) + 2 · 2 ^ L`.

The bound comes from three facts: at most `2 ^ (L - ℓ)` arms survive into phase `ℓ`, the plays
of phase `ℓ` are at most `(256 c / ε²) (16/9)^ℓ (log (3 / δ) + (ℓ + 1) log 2) + 1`, and the
series `∑ (8/9)^ℓ`, `∑ (ℓ + 1) (8/9)^ℓ` and `∑ (1/2)^ℓ` have sums `9`, `81` and `2`. With
`L = ⌈log₂ K⌉` for `K` arms (`Nat.le_pow_clog`), this is the sample complexity of median
elimination, with the constants made explicit.

## Main definitions

* `TauCeti.Bandit.medianEliminationPlays c ε δ ℓ`: the number of plays per arm in phase `ℓ` of
  median elimination.

## Main results

* `TauCeti.Bandit.le_medianEliminationPlays`, `TauCeti.Bandit.medianEliminationPlays_le`: the
  plays of each phase, from below and from above.
* `TauCeti.Bandit.phaseStart_medianEliminationPlays_le`: the bound on the last round of the
  schedule.

## References

* E. Even-Dar, S. Mannor and Y. Mansour, *Action elimination and stopping conditions for the
  multi-armed bandit and reinforcement learning problems*, J. Mach. Learn. Res. **7** (2006),
  Algorithm 4, Lemma 12 and Theorem 10.
-/

public section

namespace TauCeti.Bandit

open Finset
open scoped NNReal

/-- The number of plays per arm in phase `ℓ` of median elimination with accuracy `ε`, confidence
`δ` and variance proxy `c`: `⌈(16 c / ε_ℓ²) log (3 / δ_ℓ)⌉`, where `ε_ℓ = (3/4)^ℓ ε / 4` and
`δ_ℓ = δ / 2 ^ (ℓ + 1)`. -/
noncomputable def medianEliminationPlays (c : ℝ≥0) (ε δ : ℝ) (ℓ : ℕ) : ℕ :=
  ⌈16 * c / ((3 / 4) ^ ℓ * ε / 4) ^ 2 * Real.log (3 * 2 ^ (ℓ + 1) / δ)⌉₊

/-- Phase `ℓ` of median elimination plays each arm at least `(16 c / ε_ℓ²) log (3 / δ_ℓ)`
times. -/
theorem le_medianEliminationPlays (c : ℝ≥0) (ε δ : ℝ) (ℓ : ℕ) :
    16 * c / ((3 / 4) ^ ℓ * ε / 4) ^ 2 * Real.log (3 * 2 ^ (ℓ + 1) / δ) ≤
      medianEliminationPlays c ε δ ℓ :=
  Nat.le_ceil _

private theorem log_three_div_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ Real.log (3 / δ) := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  · exact Real.log_nonneg ((one_le_div hδ).2 (by linarith))

/-- The plays of phase `ℓ` of median elimination are at most
`(256 c / ε²) (16/9)^ℓ (log (3 / δ) + (ℓ + 1) log 2) + 1`. -/
theorem medianEliminationPlays_le (c : ℝ≥0) (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ℓ : ℕ) :
    (medianEliminationPlays c ε δ ℓ : ℝ) ≤
      256 * c * (16 / 9) ^ ℓ / ε ^ 2 * (Real.log (3 / δ) + (ℓ + 1) * Real.log 2) + 1 := by
  have hlog3 := log_three_div_nonneg hδ hδ1
  have hlog : Real.log (3 * 2 ^ (ℓ + 1) / δ) ≤ Real.log (3 / δ) + (ℓ + 1) * Real.log 2 := by
    rcases hδ.eq_or_lt with rfl | hδ
    · simp only [div_zero, Real.log_zero, zero_add]
      positivity
    · rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      rfl
  have hcoef : 16 * (c : ℝ) / ((3 / 4) ^ ℓ * ε / 4) ^ 2 = 256 * c * (16 / 9) ^ ℓ / ε ^ 2 := by
    rcases eq_or_ne ε 0 with rfl | hε
    · simp
    · have h : ((3 / 4 : ℝ) ^ ℓ) ^ 2 * (16 / 9) ^ ℓ = 1 := by
        rw [← pow_mul, mul_comm ℓ 2, pow_mul, ← mul_pow]
        norm_num
      field_simp
      linear_combination (-256 * c) * h
  have hy : 0 ≤ 256 * c * (16 / 9) ^ ℓ / ε ^ 2 * (Real.log (3 / δ) + (ℓ + 1) * Real.log 2) := by
    have := Real.log_nonneg one_le_two
    positivity
  calc (medianEliminationPlays c ε δ ℓ : ℝ)
      ≤ ⌈256 * c * (16 / 9) ^ ℓ / ε ^ 2 * (Real.log (3 / δ) + (ℓ + 1) * Real.log 2)⌉₊ := by
        rw [medianEliminationPlays, hcoef]
        exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := (Nat.ceil_lt_add_one hy).le

/-- The partial sums of `∑ (8/9)^ℓ = 9`. -/
private theorem sum_range_eight_ninths_pow_le (L : ℕ) : ∑ ℓ ∈ range L, (8 / 9 : ℝ) ^ ℓ ≤ 9 := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := L) (x := (8 / 9 : ℝ)) (by norm_num)
    (by norm_num)
  rw [← range_eq_Ico] at h
  norm_num at h
  exact h

/-- The partial sums of `∑ (ℓ + 1) (8/9)^ℓ = 81`. -/
private theorem sum_range_succ_mul_eight_ninths_pow_le (L : ℕ) :
    ∑ ℓ ∈ range L, ((ℓ : ℝ) + 1) * (8 / 9) ^ ℓ ≤ 81 := by
  have hr : ‖(8 / 9 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs, abs_of_pos]
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).sum_le_tsum (range L)
    (fun ℓ _ ↦ by positivity)
  simp only [pow_one] at h1
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr] at h1
  have h2 := sum_range_eight_ninths_pow_le L
  simp only [add_mul, one_mul, sum_add_distrib]
  norm_num at h1
  linarith

/-- **The length of median elimination.** With `L` phases on at most `2 ^ L` arms and
`0 ≤ δ ≤ 1`, the schedule of median elimination ends by round
`(256 c 2 ^ L / ε²) (9 log (3 / δ) + 81 log 2) + 2 · 2 ^ L`. -/
theorem phaseStart_medianEliminationPlays_le (c : ℝ≥0) (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {K L : ℕ} (hK : K ≤ 2 ^ L) :
    (phaseStart K (medianEliminationPlays c ε δ) L : ℝ) ≤
      256 * c * 2 ^ L / ε ^ 2 * (9 * Real.log (3 / δ) + 81 * Real.log 2) + 2 * 2 ^ L := by
  set C := 256 * (c : ℝ) / ε ^ 2
  have : 0 ≤ C := by positivity
  have hlog3 := log_three_div_nonneg hδ hδ1
  have := Real.log_nonneg one_le_two
  -- Phase `ℓ` has at most `2 ^ (L - ℓ) = 2 ^ L (1/2)^ℓ` arms, each played at most
  -- `C (16/9)^ℓ (log (3 / δ) + (ℓ + 1) log 2) + 1` times.
  have hterm : ∀ ℓ ∈ range L, ((halvingSize K ℓ * medianEliminationPlays c ε δ ℓ : ℕ) : ℝ) ≤
      2 ^ L * (C * (Real.log (3 / δ) * (8 / 9) ^ ℓ +
        Real.log 2 * (((ℓ : ℝ) + 1) * (8 / 9) ^ ℓ)) + (1 / 2) ^ ℓ) := by
    intro ℓ hℓ
    have hsize : (halvingSize K ℓ : ℝ) ≤ 2 ^ L * (1 / 2) ^ ℓ := by
      have h := (pow_sub_mul_pow (2 : ℝ) (mem_range.1 hℓ).le)
      rw [one_div_pow, ← h, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
      exact_mod_cast halvingSize_le_two_pow_sub hK ℓ
    have hpow : (1 / 2 : ℝ) ^ ℓ * (16 / 9) ^ ℓ = (8 / 9) ^ ℓ := by
      rw [← mul_pow]
      norm_num
    push_cast
    calc (halvingSize K ℓ : ℝ) * medianEliminationPlays c ε δ ℓ
        ≤ 2 ^ L * (1 / 2) ^ ℓ *
          (256 * c * (16 / 9) ^ ℓ / ε ^ 2 * (Real.log (3 / δ) + (ℓ + 1) * Real.log 2) + 1) :=
          mul_le_mul hsize (medianEliminationPlays_le c ε hδ hδ1 ℓ) (by positivity)
            (by positivity)
      _ = _ := by
        rw [← hpow]
        ring
  calc (phaseStart K (medianEliminationPlays c ε δ) L : ℝ)
      ≤ ∑ ℓ ∈ range L, 2 ^ L * (C * (Real.log (3 / δ) * (8 / 9) ^ ℓ +
          Real.log 2 * (((ℓ : ℝ) + 1) * (8 / 9) ^ ℓ)) + (1 / 2) ^ ℓ) := by
        rw [phaseStart_def, Nat.cast_sum]
        exact sum_le_sum hterm
    _ = 2 ^ L * (C * (Real.log (3 / δ) * ∑ ℓ ∈ range L, (8 / 9 : ℝ) ^ ℓ +
          Real.log 2 * ∑ ℓ ∈ range L, ((ℓ : ℝ) + 1) * (8 / 9) ^ ℓ) +
          ∑ ℓ ∈ range L, (1 / 2 : ℝ) ^ ℓ) := by
        rw [← mul_sum]
        congr 1
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 ^ L * (C * (Real.log (3 / δ) * 9 + Real.log 2 * 81) + 2) := by
        gcongr
        · exact sum_range_eight_ninths_pow_le L
        · exact sum_range_succ_mul_eight_ninths_pow_le L
        · exact sum_geometric_two_le L
    _ = _ := by
        simp only [C]
        ring

end TauCeti.Bandit
