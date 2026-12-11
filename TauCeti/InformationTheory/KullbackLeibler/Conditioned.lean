/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Relative entropy of conditioning on an event

The likelihood ratio on the event is the reciprocal of its probability, so the divergence
from the conditional law to the original probability law is minus the log probability.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α] {q : Measure α} [IsProbabilityMeasure q] {s : Set α}

/-- Conditioning the proposal on an event gives a weight proportional to its indicator. -/
theorem toReal_rnDeriv_cond {q : Measure α} [IsFiniteMeasure q] (hs : MeasurableSet s) :
    (fun x ↦ ((cond q s).rnDeriv q x).toReal) =ᵐ[q] s.indicator (fun _ ↦ (q.real s)⁻¹) := by
  by_cases h : q s = 0
  · rw [cond_eq_zero_of_meas_eq_zero h]
    filter_upwards [rnDeriv_zero q] with x hx
    simp [hx, measureReal_def, h]
  have ha := rnDeriv_smul_left_of_ne_top (q.restrict s) q (ENNReal.inv_ne_top.mpr h)
  filter_upwards [ha, rnDeriv_restrict_self q hs] with x hx hx'
  change (((q s)⁻¹ • q.restrict s).rnDeriv q x).toReal = _
  rw [hx, Pi.smul_apply, smul_eq_mul, hx']
  by_cases hm : x ∈ s <;> simp [hm, measureReal_def]

/-- The KL divergence from the conditioned target to the proposal is exactly the
logarithm of the reciprocal of the event probability. -/
theorem klDiv_cond (hs : MeasurableSet s) (h : q s ≠ 0) :
    klDiv (cond q s) q = ENNReal.ofReal (Real.log ((q.real s)⁻¹)) := by
  have : IsProbabilityMeasure (cond q s) := cond_isProbabilityMeasure h
  have hw := (cond_absolutelyContinuous (μ := q) (s := s)).ae_le (toReal_rnDeriv_cond hs)
  have he : llr (cond q s) q =ᵐ[cond q s] fun _ ↦ Real.log ((q.real s)⁻¹) := by
    filter_upwards [hw, ae_cond_mem hs] with x hx hm
    change Real.log (((cond q s).rnDeriv q x).toReal) = _
    rw [hx, Set.indicator_of_mem hm]
  rw [klDiv_of_ac_of_integrable cond_absolutelyContinuous (integrable_const _ |>.congr he.symm),
    integral_congr_ae he, integral_const]
  simp [measureReal_def]

/-- For conditioning, the Chatterjee–Diaconis sample scale is exactly the reciprocal hit
probability. At this scale one expects a single draw from the target support. -/
theorem exp_toReal_klDiv_cond (hs : MeasurableSet s) (h : q s ≠ 0) :
    Real.exp (klDiv (cond q s) q).toReal = (q.real s)⁻¹ := by
  have hp : 0 < q.real s := ENNReal.toReal_pos h (measure_ne_top _ _)
  have hle : 1 ≤ (q.real s)⁻¹ := (one_le_inv₀ hp).2 measureReal_le_one
  rw [klDiv_cond hs h, ENNReal.toReal_ofReal (Real.log_nonneg hle), Real.exp_log (inv_pos.mpr hp)]

end InformationTheory
