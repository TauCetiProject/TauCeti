/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The moment series of an exponential transform

For a real or complex random variable `X` and a scalar `t`, term-by-term integration of the
exponential series gives `∫ exp (t X) dμ = ∑ k, t ^ k / k! * ∫ X ^ k dμ`, provided that
`exp (‖t‖ ‖X‖)` is integrable. This holds in particular for every `t` when `X` is bounded and `μ`
is finite. For real `X` and `t` it is the expansion of the moment-generating function in moments.

## Main results

* `MeasureTheory.AEStronglyMeasurable.hasSum_integral_exp_mul`: the moment series of a real or
  complex variable.
* `MeasureTheory.AEStronglyMeasurable.hasSum_integral_exp_mul_of_norm_le`: the case of a bounded
  variable and a finite measure.
* `AEMeasurable.hasSum_mgf`: the moment series of a moment-generating function.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Nat

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace MeasureTheory.AEStronglyMeasurable

variable {𝕜 : Type*} [RCLike 𝕜] {X : Ω → 𝕜}

/-- The integral of `exp (t * X)`, for a real or complex variable `X`, is the sum of the moment
series `∑ k, t ^ k / k! * ∫ X ^ k dμ` when `exp (‖t‖ * ‖X‖)` is integrable. -/
theorem hasSum_integral_exp_mul (hX : AEStronglyMeasurable X μ) {t : 𝕜}
    (ht : Integrable (fun ω ↦ Real.exp (‖t‖ * ‖X ω‖)) μ) :
    HasSum (fun k : ℕ ↦ t ^ k / k ! * ∫ ω, X ω ^ k ∂μ)
      (∫ ω, NormedSpace.exp (t * X ω) ∂μ) := by
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun k ω ↦ (‖t‖ * ‖X ω‖) ^ k / k !)
    (fun k ↦ (hX.pow k).const_mul _) (fun k ↦ ?_)
    (.of_forall fun _ ↦ Real.summable_pow_div_factorial _) ?_ (.of_forall fun ω ↦ ?_)
  · exact .of_forall fun ω ↦ by simp [div_mul_eq_mul_div, mul_pow]
  · exact ht.congr (.of_forall fun ω ↦ by
      simp only [Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq])
  · simpa only [div_mul_eq_mul_div, ← mul_pow] using
      NormedSpace.expSeries_div_hasSum_exp (t * X ω)

/-- The integral of `exp (t * X)` over a finite measure, for a real or complex variable `X` that is
bounded almost everywhere, is the sum of the moment series `∑ k, t ^ k / k! * ∫ X ^ k dμ`, for
every `t`. -/
theorem hasSum_integral_exp_mul_of_norm_le [IsFiniteMeasure μ] (hX : AEStronglyMeasurable X μ)
    {b : ℝ} (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t : 𝕜) :
    HasSum (fun k : ℕ ↦ t ^ k / k ! * ∫ ω, X ω ^ k ∂μ)
      (∫ ω, NormedSpace.exp (t * X ω) ∂μ) :=
  hX.hasSum_integral_exp_mul
    (integrable_exp_mul_of_le ‖t‖ b (norm_nonneg t) hX.norm.aemeasurable hb)

end MeasureTheory.AEStronglyMeasurable

/-- The moment-generating function of a real random variable `X` at `t` is the sum of the moment
series `∑ k, t ^ k / k! * ∫ X ^ k dμ` when `exp (|t| * |X|)` is integrable. -/
theorem AEMeasurable.hasSum_mgf {X : Ω → ℝ} {t : ℝ} (hX : AEMeasurable X μ)
    (ht : Integrable (fun ω ↦ Real.exp (|t| * |X ω|)) μ) :
    HasSum (fun k : ℕ ↦ t ^ k / k ! * ∫ ω, X ω ^ k ∂μ) (mgf X μ t) := by
  simpa only [Real.exp_eq_exp_ℝ, mgf] using
    hX.aestronglyMeasurable.hasSum_integral_exp_mul (t := t)
      (by simpa only [Real.norm_eq_abs] using ht)
