/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating periodized functions

An integrable function on the real line can be periodized by summing its integer translates.
The sum is integrable over a unit interval, and its integral is the integral of the original
function. The product integrability statement also allows Fubini to be applied before summing.
-/

public noncomputable section

open MeasureTheory Set

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E}

omit [NormedSpace ℝ E] in
/-- Integer translates of an integrable function are jointly integrable over counting measure
and a unit interval. -/
theorem Integrable.integrable_count_prod_comp_add_int (hf : Integrable f) :
    Integrable (fun p : ℤ × ℝ ↦ f (p.2 + p.1))
      (Measure.count.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hi (n : ℤ) : Integrable (fun t : ℝ ↦ f (t + n))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hf.comp_add_right (n : ℝ)).integrableOn
  have hs : Summable (fun n : ℤ ↦ ∫ t in Ioc (0 : ℝ) 1, ‖f (t + n)‖) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      hf.norm.hasSum_intervalIntegral_comp_add_int.summable
  have hm' : AEStronglyMeasurable (fun p : ℤ × ℝ ↦ f (p.2 + p.1))
      (Measure.count.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.count, Measure.prod_sum_left]
    apply aestronglyMeasurable_sum_measure_iff.mpr
    intro n
    rw [Measure.dirac_prod]
    exact (measurableEmbedding_prodMk_left n).aestronglyMeasurable_map_iff.mpr (hi n).1
  apply (integrable_prod_iff hm').2
  refine ⟨Filter.Eventually.of_forall hi, integrable_count_iff.mpr ?_⟩
  simpa only [Function.comp_def, Pi.add_apply,
    Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))] using hs

/-- The sum of the integer translates of an integrable function is integrable over a unit
interval. -/
theorem Integrable.integrableOn_tsum_comp_add_int [CompleteSpace E] (hf : Integrable f) :
    IntegrableOn (fun t : ℝ ↦ ∑' n : ℤ, f (t + n)) (Ioc 0 1) :=
  integrable_tsum_of_integrable_prod_count (hf.integrable_count_prod_comp_add_int).swap

/-- Integrating the periodization over a unit interval recovers the integral on the line. -/
theorem Integrable.integral_tsum_comp_add_int (hf : Integrable f) :
    (∫ t in Ioc (0 : ℝ) 1, ∑' n : ℤ, f (t + n)) = ∫ t, f t := by
  have hi (n : ℤ) : Integrable (fun t : ℝ ↦ f (t + n))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hf.comp_add_right (n : ℝ)).integrableOn
  have hs : Summable (fun n : ℤ ↦ ∫ t in Ioc (0 : ℝ) 1, ‖f (t + n)‖) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      hf.norm.hasSum_intervalIntegral_comp_add_int.summable
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simpa only [intervalIntegral.integral_of_le zero_le_one] using
    hf.hasSum_intervalIntegral_comp_add_int.tsum_eq

end MeasureTheory
