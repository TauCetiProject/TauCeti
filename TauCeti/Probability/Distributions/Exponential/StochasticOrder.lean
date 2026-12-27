/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.StochasticOrder.HazardRate
public import TauCeti.Probability.StochasticOrder.LocationScale
import TauCeti.Probability.Distributions.Gamma.StochasticOrder

/-!
# Stochastic orders on the exponential family

For positive rates the likelihood ratio, hazard rate, usual and dispersive orders all
compare rates in the reverse direction. The star order holds in both directions. We also
record what happens for nonpositive rates, where `expMeasure` is the zero measure. Its
cdf and interior quantiles are those of the point mass at zero, whereas the products in
the likelihood ratio and hazard rate tests vanish.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

open Probability

variable {r s : ℝ}

/-- Usual stochastic order on exponential laws, including the zero-measure convention. -/
theorem cdf_expMeasure_le_iff :
    (∀ x, cdf (expMeasure s) x ≤ cdf (expMeasure r) x) ↔ r ≤ 0 ∨ 0 < s ∧ s ≤ r := by
  rcases le_or_gt r 0 with hr | hr
  · refine iff_of_true (fun x ↦ ?_) (.inl hr)
    rw [expMeasure_of_nonpos hr, cdf_zero]
    split_ifs with hx
    · exact cdf_le_one _ _
    rcases le_or_gt s 0 with hs | hs
    · simp [expMeasure_of_nonpos hs, cdf_zero, hx]
    · simp [cdf_expMeasure_eq hs, hx]
  rw [or_iff_right hr.not_ge]
  rcases le_or_gt s 0 with hs | hs
  · simp only [expMeasure_of_nonpos hs, hs.not_gt, false_and, iff_false]
    intro h
    exact one_pos.not_ge (by simpa [cdf_zero, cdf_expMeasure_eq hr] using h 0 : (1 : ℝ) ≤ 0)
  rw [and_iff_right hs]
  constructor
  · intro h
    simpa only [cdf_expMeasure_eq hr, cdf_expMeasure_eq hs, ite_eq_left zero_le_one, mul_one,
      sub_le_sub_iff_left, Real.exp_le_exp, neg_le_neg_iff] using h 1
  · intro h
    have := isProbabilityMeasure_expMeasure hr
    have := isProbabilityMeasure_expMeasure hs
    have hh : LikelihoodRatioLE (expMeasure r) (expMeasure s) :=
      likelihoodRatioLE_gammaMeasure zero_lt_one le_rfl hs h
    exact hh.hazardRateLE.cdf_le

/-- The hazard-rate order compares rates in reverse for positive rates. Either zero
measure makes the product comparison automatic. -/
theorem hazardRateLE_expMeasure_iff :
    HazardRateLE (expMeasure r) (expMeasure s) ↔ r ≤ 0 ∨ s ≤ r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [hazardRateLE_def, hr]
  rcases le_or_gt s 0 with hs | hs
  · simp [hazardRateLE_def, expMeasure_of_nonpos hs, hs.trans hr.le]
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  rw [or_iff_right hr.not_ge]
  exact ⟨fun h ↦ ((cdf_expMeasure_le_iff.mp h.cdf_le).resolve_left hr.not_ge).2,
    fun h ↦ (show LikelihoodRatioLE (expMeasure r) (expMeasure s) from
      likelihoodRatioLE_gammaMeasure zero_lt_one le_rfl hs h).hazardRateLE⟩

/-- Exact likelihood-ratio criterion for exponential measures. -/
theorem likelihoodRatioLE_expMeasure_iff :
    LikelihoodRatioLE (expMeasure r) (expMeasure s) ↔ r ≤ 0 ∨ s ≤ r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [likelihoodRatioLE_def, hr]
  rcases le_or_gt s 0 with hs | hs
  · simp [likelihoodRatioLE_def, expMeasure_of_nonpos hs, hs.trans hr.le]
  have := isProbabilityMeasure_expMeasure hr
  exact ⟨fun h ↦ hazardRateLE_expMeasure_iff.mp h.hazardRateLE,
    fun h ↦ likelihoodRatioLE_gammaMeasure zero_lt_one le_rfl hs (h.resolve_left hr.not_ge)⟩

/-- The common scale representation for strictly positive rates. -/
private theorem expMeasure_eq_map_unit (hr : 0 < r) :
    expMeasure r = (expMeasure 1).map (fun x ↦ 0 + r⁻¹ * x) := by
  simp [expMeasure_map_const_mul (inv_pos.mpr hr)]

/-- Dispersive order on exponential laws, with the same rate test as usual order. -/
theorem dispersiveLE_expMeasure_iff :
    DispersiveLE (expMeasure r) (expMeasure s) ↔ r ≤ 0 ∨ 0 < s ∧ s ≤ r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [dispersiveLE_def]
    refine iff_of_true (fun u v hu huv hv ↦ ?_) (.inl hr)
    rw [expMeasure_of_nonpos hr, Measure.quantile_zero, Measure.quantile_zero, sub_self]
    exact sub_nonneg.mpr ((expMeasure s).monotoneOn_quantile ⟨hu, huv.trans_lt hv⟩
      ⟨hu.trans_le huv, hv⟩ huv)
  rw [or_iff_right hr.not_ge]
  rcases le_or_gt s 0 with hs | hs
  · have := isProbabilityMeasure_expMeasure hr
    simp only [expMeasure_of_nonpos hs, hs.not_gt, false_and, iff_false]
    intro h
    have hq := dispersiveLE_def.mp h (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [Measure.quantile_zero, Measure.quantile_zero, sub_self, sub_nonpos] at hq
    exact ((expMeasure r).strictMonoOn_quantile_of_noAtoms
      (show (1 / 4 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num) (by norm_num)).not_ge hq
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [expMeasure_eq_map_unit hr, expMeasure_eq_map_unit hs,
    dispersiveLE_map_const_add_const_mul_iff _ _ (inv_pos.mpr hr).le (inv_pos.mpr hs).le,
    or_iff_left (Measure.not_isDegenerate_of_nullSingletonClass _), inv_le_inv₀ hr hs,
    and_iff_right hs]

/-- All exponential laws agree up to scale, so the star order holds in both directions. -/
theorem starOrderLE_expMeasure (r s : ℝ) : StarOrderLE (expMeasure r) (expMeasure s) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [starOrderLE_def, expMeasure_of_nonpos hr, Measure.quantile_zero]
  rcases le_or_gt s 0 with hs | hs
  · simp [starOrderLE_def, expMeasure_of_nonpos hs, Measure.quantile_zero]
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [expMeasure_eq_map_unit hr, expMeasure_eq_map_unit hs,
    starOrderLE_map_const_add_const_mul_iff _ _ (inv_pos.mpr hr).le (inv_pos.mpr hs).le]
  simp

end TauCeti
