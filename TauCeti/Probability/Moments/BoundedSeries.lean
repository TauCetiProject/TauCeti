/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The moment series of a bounded variable

For an almost everywhere bounded variable `X` under a finite measure, the exponential series
`exp (t X) = ∑ k, (t X) ^ k / k!` may be integrated term by term, dominated by the series of
`exp (|t| b)` for a bound `b`. So the moment-generating function is the sum of its moment series at
every real tilt.

## Main results

* `AEMeasurable.hasSum_mgf_of_abs_le`: `E exp (t X) = ∑ k, t ^ k / k! * E X ^ k`.
-/

public section

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The moment-generating function of a bounded variable is the exponential series of its
moments.** If `μ` is finite, `X` is almost everywhere measurable and `|X| ≤ b` almost everywhere,
then `E exp (t X) = ∑ k, t ^ k / k! * E X ^ k` for every real `t`. -/
theorem _root_.AEMeasurable.hasSum_mgf_of_abs_le [IsFiniteMeasure μ] {X : Ω → ℝ} {b : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b) (t : ℝ) :
    HasSum (fun k : ℕ ↦ t ^ k / k.factorial * ∫ ω, X ω ^ k ∂μ) (mgf X μ t) := by
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun k _ ↦ (|t| * b) ^ k / k.factorial)
    (fun k ↦ ((hX.pow_const k).const_mul _).aestronglyMeasurable) (fun k ↦ ?_)
    (.of_forall fun _ ↦ summable_pow_div_factorial _) (integrable_const _)
    (.of_forall fun ω ↦ ?_)
  · filter_upwards [hb] with ω hω
    rw [div_mul_eq_mul_div, ← mul_pow, norm_div, norm_pow, norm_natCast, norm_mul, norm_eq_abs,
      norm_eq_abs]
    gcongr
  · simpa only [div_mul_eq_mul_div, ← mul_pow, ← Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (t * X ω)

