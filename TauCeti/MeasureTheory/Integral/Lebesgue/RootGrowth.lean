/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Exponential growth of a sequence of functions and of its integrals

For functions `u n` with values in `[0, ∞]`, the integrals `∫⁻ x, u n x ∂μ` control the exponential
growth of the sequence `n ↦ u n x` at almost every point: the upper growth rate
`limsup (u n x) ^ (1 / n)` is at most `limsup (∫⁻ x, u n x ∂μ) ^ (1 / n)`. The functions need not be
related to one another, and the measure is arbitrary. In probability this turns a bound on the means
of a process, such as the generation sizes of a branching process, into an almost sure bound on its
growth.

## Main statements

* `MeasureTheory.ae_eventually_lt_pow_of_limsup_lintegral_lt`: if
  `limsup (∫⁻ x, u n x ∂μ) ^ (1 / n) < c`, then almost everywhere `u n x < c ^ n` for all large `n`.
* `MeasureTheory.ae_limsup_rpow_inv_le_limsup_lintegral`: almost everywhere,
  `limsup (u n x) ^ (1 / n) ≤ limsup (∫⁻ x, u n x ∂μ) ^ (1 / n)`.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ℕ → α → ℝ≥0∞}

/-- If `c` is larger than the upper growth rate of the integrals of `u n`, then almost everywhere
`u n x < c ^ n` for all large `n`. -/
theorem ae_eventually_lt_pow_of_limsup_lintegral_lt (hu : ∀ n, AEMeasurable (u n) μ) {c : ℝ≥0∞}
    (hc : limsup (fun n : ℕ ↦ (∫⁻ x, u n x ∂μ) ^ (n : ℝ)⁻¹) atTop < c) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, u n x < c ^ n := by
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hb0 : b ≠ 0 := (zero_le.trans_lt hab).ne'
  have hr : a / b < 1 := ENNReal.div_lt_of_lt_mul (by rwa [one_mul])
  -- by Markov's inequality, `{b ^ n ≤ u n}` has measure at most `(a / b) ^ n`
  have hle : ∀ᶠ n in atTop, μ {x | b ^ n ≤ u n x} ≤ (a / b) ^ n := by
    filter_upwards [eventually_lt_of_limsup_lt ha, eventually_gt_atTop 0] with n hn hn0
    rw [ENNReal.rpow_inv_lt_iff (Nat.cast_pos.2 hn0), ENNReal.rpow_natCast] at hn
    calc μ {x | b ^ n ≤ u n x} ≤ (∫⁻ x, u n x ∂μ) / b ^ n :=
          meas_ge_le_lintegral_div (hu n) (pow_ne_zero n hb0) (ENNReal.pow_ne_top hbc.ne_top)
      _ ≤ a ^ n / b ^ n := by gcongr
      _ = (a / b) ^ n := by simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  have hsum : ∑' n : ℕ, (a / b) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr)
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le hsum hle]
    with x hx
  filter_upwards [hx] with n hn
  exact (not_le.1 hn).trans_le (by gcongr)

/-- **The growth rate of a sequence of functions is at most that of its integrals.** For functions
`u n` with values in `[0, ∞]`, the upper growth rate `limsup (u n x) ^ (1 / n)` is, at almost every
point `x`, at most the upper growth rate `limsup (∫⁻ x, u n x ∂μ) ^ (1 / n)` of the integrals. -/
theorem ae_limsup_rpow_inv_le_limsup_lintegral (hu : ∀ n, AEMeasurable (u n) μ) :
    ∀ᵐ x ∂μ, limsup (fun n : ℕ ↦ u n x ^ (n : ℝ)⁻¹) atTop ≤
      limsup (fun n : ℕ ↦ (∫⁻ x, u n x ∂μ) ^ (n : ℝ)⁻¹) atTop := by
  set L := limsup (fun n : ℕ ↦ (∫⁻ x, u n x ∂μ) ^ (n : ℝ)⁻¹) atTop
  rcases eq_or_ne L ∞ with hL | hL
  · simp [hL]
  have h : ∀ᵐ x ∂μ, ∀ c > L, limsup (fun n : ℕ ↦ u n x ^ (n : ℝ)⁻¹) atTop ≤ c := by
    have := nhdsGT_neBot_of_exists_gt ⟨∞, hL.lt_top⟩
    refine TauCeti.ae_forall_gt_of_frequently_nhdsGT
      (fun x c c' hcc' hx ↦ hx.trans hcc') (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with c hc
    filter_upwards [ae_eventually_lt_pow_of_limsup_lintegral_lt hu hc] with x hx
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hx, eventually_gt_atTop 0] with n hn hn0
    rw [ENNReal.rpow_inv_le_iff (Nat.cast_pos.2 hn0), ENNReal.rpow_natCast]
    exact hn.le
  filter_upwards [h] with x hx using le_of_forall_gt_imp_ge_of_dense hx

end MeasureTheory
