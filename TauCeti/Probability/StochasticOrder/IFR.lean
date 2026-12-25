/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Probability.StochasticOrder.Map
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Group.Convolution.LIntegral

/-!
# Convolution and the hazard rate order

Convolution with a law of increasing failure rate (IFR), meaning that its survival function is
log-concave, preserves the hazard rate order. The summands may have atoms.

* `TauCeti.HazardRateLE.stochasticLE_withDensity` compares two laws after weighting both by
  the same increasing function and cross-multiplying by their new masses.
* `TauCeti.HazardRateLE.lintegral_mul_lintegral_le` compares integrals of a pair of functions
  with increasing ratio when the denominator is increasing.
* `TauCeti.HazardRateLE.conv` applies this to two translates of the survival function.
  Log-concavity gives the ratio comparison by `TauCeti.LogConcave.mul_le_mul_add_sub`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  Lemma 1.B.3, p. 18, and Theorem 1.B.4, p. 19.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Across a cut at an upper set `U`, rescaling by the opposite tail mass orders the
restrictions above the cut and gives the reverse comparison below the cut. -/
private theorem HazardRateLE.stochasticLE_restrict_and_compl (h : HazardRateLE μ ν)
    {U : Set ℝ} (hU : IsUpperSet U) :
    StochasticLE (ν U • μ.restrict U) (μ U • ν.restrict U) ∧
      StochasticLE (μ U • ν.restrict Uᶜ) (ν U • μ.restrict Uᶜ) := by
  have tail {A B : Set ℝ} (hA : IsUpperSet A) (hB : IsUpperSet B) (hBA : B ⊆ A) :
      ν A * μ B ≤ μ A * ν B := by
    rw [mul_comm (ν A), ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    exact h.measureReal_mul_le_of_isUpperSet hA hB hBA
  constructor
  · refine (stochasticLE_def _ _).mpr fun V hVm hV ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hVm]
    exact tail hU (hV.inter hU) inter_subset_right
  · refine (stochasticLE_def _ _).mpr fun V hVm hV ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hVm, ← Set.sdiff_eq]
    rcases hV.total hU with hVU | hUV
    · simp [sdiff_eq_empty.mpr hVU]
    -- Subtract the common contribution of U from the comparison for V ⊇ U.
    have hm := hU.ordConnected.measurableSet
    rw [measure_sdiff hUV hm.nullMeasurableSet (measure_ne_top ν U),
      measure_sdiff hUV hm.nullMeasurableSet (measure_ne_top μ U),
      ENNReal.mul_sub (fun _ _ ↦ measure_ne_top μ U),
      ENNReal.mul_sub (fun _ _ ↦ measure_ne_top ν U)]
    exact tsub_le_tsub (by simpa only [mul_comm] using tail hV hU hUV) (mul_comm _ _).le

/-- Weighting two finite measures in hazard rate order by a common nondecreasing function
gives stochastic order after cross-multiplication by the weighted masses. This formulation
also covers zero and infinite weighted masses. -/
theorem HazardRateLE.stochasticLE_withDensity (h : HazardRateLE μ ν) {f : ℝ → ℝ≥0∞}
    (hf : Monotone f) :
    StochasticLE ((∫⁻ x, f x ∂ν) • μ.withDensity f) ((∫⁻ x, f x ∂μ) • ν.withDensity f) := by
  refine (stochasticLE_def _ _).mpr fun U hm hU ↦ ?_
  simp only [smul_apply, smul_eq_mul, withDensity_apply f hm]
  by_cases hzero : μ U = 0
  · simp [Measure.restrict_eq_zero.mpr hzero]
  obtain ⟨ha, hb⟩ := h.stochasticLE_restrict_and_compl hU
  have h₁ := ha.lintegral_le hf.measurable hf
  have h₂ := hb.lintegral_le hf.measurable hf
  simp only [lintegral_smul_measure, smul_eq_mul] at h₁ h₂
  -- The products of the two upper tails agree. Compare the remaining cross terms
  -- by multiplying through by the positive, finite mass μ U.
  rw [← lintegral_add_compl f hm (μ := ν), ← lintegral_add_compl f hm (μ := μ),
    add_mul, add_mul, mul_comm (∫⁻ x in U, f x ∂ν)]
  refine add_le_add le_rfl ((ENNReal.mul_le_mul_iff_right hzero (measure_ne_top μ U)).mp ?_)
  calc
    _ = (μ U * ∫⁻ x in Uᶜ, f x ∂ν) * ∫⁻ x in U, f x ∂μ := by rw [mul_assoc]
    _ ≤ (ν U * ∫⁻ x in Uᶜ, f x ∂μ) * ∫⁻ x in U, f x ∂μ := by gcongr
    _ = (∫⁻ x in Uᶜ, f x ∂μ) * (ν U * ∫⁻ x in U, f x ∂μ) := by ac_rfl
    _ ≤ (∫⁻ x in Uᶜ, f x ∂μ) * (μ U * ∫⁻ x in U, f x ∂ν) := by gcongr
    _ = _ := by ac_rfl

/-- For finite measures in hazard rate order, a nondecreasing finite-valued weight `L`
and a nondecreasing ratio `K / L` give an ordered ratio of integrals. Both ratio comparisons
are cross-multiplied, so no positivity or integrability assumptions are needed. -/
theorem HazardRateLE.lintegral_mul_lintegral_le (h : HazardRateLE μ ν) {K L : ℝ → ℝ≥0∞}
    (hL : Monotone L) (hfin : ∀ x, L x ≠ ∞)
    (hKL : ∀ ⦃a b⦄, a ≤ b → K a * L b ≤ L a * K b) :
    (∫⁻ x, K x ∂μ) * (∫⁻ x, L x ∂ν) ≤ (∫⁻ x, L x ∂μ) * (∫⁻ x, K x ∂ν) := by
  by_cases hzero : ∀ x, L x = 0
  · simp [hzero]
  obtain ⟨b, hb⟩ := not_forall.mp hzero
  -- A zero of L is also a zero of K, by comparison with any point where L is positive.
  have hz (x : ℝ) (hx : L x = 0) : K x = 0 := by
    have hxb : x ≤ b := le_of_not_ge fun hbx ↦ hb (nonpos_iff_eq_zero.mp (hx ▸ hL hbx))
    have hle := hKL hxb
    rw [hx, zero_mul, nonpos_iff_eq_zero] at hle
    exact (mul_eq_zero.mp hle).resolve_right hb
  have hr : Monotone fun x ↦ K x / L x := by
    intro x y hxy
    by_cases hx : L x = 0
    · simp [hz x hx]
    have hy := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hx) (hL hxy))
    exact (ENNReal.div_le_div_iff hx (hfin x) hy (hfin y)).mpr
      ((hKL hxy).trans_eq (mul_comm _ _))
  have heq (x : ℝ) : L x * (K x / L x) = K x :=
    ENNReal.mul_div_cancel' (hz x) fun ht ↦ (hfin x ht).elim
  have hle := (h.stochasticLE_withDensity hL).lintegral_le hr.measurable hr
  rw [mul_comm]
  simpa only [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hL.measurable hr.measurable, Pi.mul_apply, heq]
    using hle

/-- **IFR convolution.** Convolution with a finite measure whose survival function is
log-concave preserves the hazard rate order. -/
theorem HazardRateLE.conv (h : HazardRateLE μ ν) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hlc : LogConcave fun x : ℝ ↦ ρ (Ioi x)) : HazardRateLE (μ ∗ ρ) (ν ∗ ρ) := by
  have htail (σ : Measure ℝ) (t : ℝ) : (σ ∗ ρ) (Ioi t) = ∫⁻ a, ρ (Ioi (t - a)) ∂σ := by
    rw [Measure.conv_apply_eq_lintegral_left measurableSet_Ioi]
    simp only [Ioi, mem_ofPred_eq, sub_lt_iff_lt_add']
  refine hazardRateLE_def.mpr fun x y hxy ↦ ?_
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (by finiteness)
  simp only [htail]
  refine h.lintegral_mul_lintegral_le (fun a b hab ↦
    measure_mono (Ioi_subset_Ioi (sub_le_sub_left hab x))) (fun _ ↦ measure_ne_top _ _) ?_
  intro a b hab
  have htp := hlc.mul_le_mul_add_sub (s := x - b) (u := x - a) (t := y - a)
    (sub_le_sub_left hab x) (sub_le_sub_right hxy a)
  rw [show x - b + (y - a) - (x - a) = y - b by ring, mul_comm] at htp
  exact htp

end TauCeti
