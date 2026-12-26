/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The reciprocal away from the origin

For `ε > 0`, the function `t ↦ t⁻¹` cut off to `{t : ℝ | ε < |t|}` is bounded by `ε⁻¹`, and at
infinity it is dominated by a constant multiple of `(1 + |t|)⁻¹`, whose `q`-th power is integrable
for `q > 1`. So it lies in `L^q` for every `1 < q ≤ ∞`
(`TauCeti.memLp_indicator_inv_of_one_lt`). This is the truncated Hilbert kernel.

In particular it is integrable on every bounded interval
(`TauCeti.intervalIntegrable_indicator_inv`), and its integral from `0` to `u` is `log (|u| / ε)`
once `ε ≤ |u|` (`TauCeti.integral_indicator_inv`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The reciprocal cut off to `{t | ε < |t|}`, `ε > 0`, lies in `L^q` for every `1 < q ≤ ∞`. -/
theorem memLp_indicator_inv_of_one_lt {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : 1 < q) :
    MemLp ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹) q := by
  have hS : MeasurableSet {t : ℝ | ε < |t|} := measurableSet_lt measurable_const (by fun_prop)
  have hk : AEStronglyMeasurable ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹) volume :=
    (measurable_inv.indicator hS).aestronglyMeasurable
  rcases eq_or_ne q ∞ with rfl | hq_top
  · refine memLp_top_of_bound hk ε⁻¹ (.of_forall fun t ↦ ?_)
    by_cases ht : ε < |t|
    · rw [indicator_of_mem ht, norm_inv, Real.norm_eq_abs]
      exact inv_anti₀ hε ht.le
    · rw [indicator_of_notMem ht, norm_zero]
      positivity
  set s := q.toReal
  have hs : 1 < s := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq
  refine (integrable_norm_rpow_iff hk (zero_lt_one.trans hq).ne' hq_top).1 ?_
  refine Integrable.mono' (((integrable_one_add_norm (E := ℝ) (μ := volume) (r := s)
    (by simpa using hs)).const_mul ((1 + ε⁻¹) ^ s)))
    (hk.norm.aemeasurable.pow_const s).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases ht : ε < |t|
  · have ht0 : 0 < |t| := hε.trans ht
    have hkey : |t|⁻¹ ≤ (1 + ε⁻¹) * (1 + |t|)⁻¹ := by
      have heq : |t|⁻¹ = (|t|⁻¹ + 1) * (1 + |t|)⁻¹ := by
        field_simp
      rw [heq, add_comm (1 : ℝ) ε⁻¹]
      gcongr
    rw [indicator_of_mem ht, norm_inv, Real.norm_eq_abs, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  · rw [indicator_of_notMem ht, norm_zero, Real.zero_rpow (by positivity)]
    positivity

/-- The reciprocal cut off to `{t | ε < |t|}`, `ε > 0`, is integrable on every bounded interval. -/
theorem intervalIntegrable_indicator_inv {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    IntervalIntegrable ({t : ℝ | ε < |t|}.indicator (·⁻¹)) volume a b :=
  (((memLp_indicator_inv_of_one_lt hε ENNReal.one_lt_two).locallyIntegrable
    one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- The integral from `0` to `u` of the reciprocal cut off to `{t | ε < |t|}` is `log (|u| / ε)`,
for `0 < ε ≤ |u|`. -/
theorem integral_indicator_inv {ε u : ℝ} (hε : 0 < ε) (hu : ε ≤ |u|) :
    ∫ t in (0 : ℝ)..u, {t : ℝ | ε < |t|}.indicator (·⁻¹) t = Real.log (|u| / ε) := by
  -- The integrand is odd, so its primitive from `0` is even.
  wlog hu₀ : 0 ≤ u generalizing u
  · have h := this (u := -u) (by rwa [abs_neg]) (by linarith)
    have hodd (t : ℝ) : {t : ℝ | ε < |t|}.indicator (·⁻¹) (-t) =
        -{t : ℝ | ε < |t|}.indicator (·⁻¹) t := by
      by_cases ht : ε < |t| <;> simp [ht]
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := u)
      ({t : ℝ | ε < |t|}.indicator (·⁻¹))
    simp only [hodd, intervalIntegral.integral_neg, neg_zero] at hneg
    rw [intervalIntegral.integral_symm 0 (-u), neg_inj, h, abs_neg] at hneg
    exact hneg
  rw [abs_of_nonneg hu₀] at hu ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_indicator_inv hε 0 ε) (intervalIntegrable_indicator_inv hε ε u),
    ← integral_inv_of_pos hε (hε.trans_le hu)]
  have h₁ : ∫ t in (0 : ℝ)..ε, {t : ℝ | ε < |t|}.indicator (·⁻¹) t = 0 := by
    refine intervalIntegral.integral_zero_ae (.of_forall fun t ht ↦ indicator_of_notMem ?_ _)
    rw [uIoc_of_le hε.le] at ht
    simpa [abs_of_pos ht.1] using ht.2
  have h₂ : ∫ t in ε..u, {t : ℝ | ε < |t|}.indicator (·⁻¹) t = ∫ t in ε..u, t⁻¹ := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ indicator_of_mem ?_ _)
    rw [uIoc_of_le hu] at ht
    exact ht.1.trans_le (le_abs_self t)
  rw [h₁, h₂, zero_add]

end TauCeti
