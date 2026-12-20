/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The generating function of independent Poisson counts

For a real or complex number `z`, a Poisson variable `K` with mean `r` satisfies
`𝔼 z ^ K = exp (r (z - 1))`. For independent Poisson variables `K i` with means `r i`, indexed by a
finite type, `𝔼 ∏ᵢ z i ^ K i = exp (∑ᵢ r i (z i - 1))`.

## Main results

* `TauCeti.Probability.integral_pow_poissonMeasure`: the generating function of a Poisson law at a
  real or complex number.
* `TauCeti.Probability.integral_prod_pow_pi_poissonMeasure`: the joint generating function of a
  finite product of Poisson laws.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace TauCeti.Probability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The generating function of a Poisson law at a real or complex number `z`:
`∑ₖ e^{-r} r ^ k / k! * z ^ k = exp (r (z - 1))`. -/
theorem integral_pow_poissonMeasure (r : ℝ≥0) (z : 𝕜) :
    ∫ k, z ^ k ∂poissonMeasure r = NormedSpace.exp (((r : ℝ) : 𝕜) * (z - 1)) := by
  have hexp : ((Real.exp (-r) : ℝ) : 𝕜) = NormedSpace.exp (-((r : ℝ) : 𝕜)) := by
    rw [Real.exp_eq_exp_ℝ, ← RCLike.ofReal_neg]
    exact NormedSpace.map_exp (RCLike.ofRealAm (K := 𝕜)) RCLike.continuous_ofReal _
  rw [integral_poissonMeasure, mul_sub, mul_one, sub_eq_neg_add, NormedSpace.exp_add, ← hexp,
    ← (NormedSpace.expSeries_div_hasSum_exp (((r : ℝ) : 𝕜) * z)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

/-- The joint generating function of independent Poisson variables at real or complex numbers `z i`:
`𝔼 ∏ᵢ z i ^ K i = exp (∑ᵢ r i (z i - 1))`. -/
theorem integral_prod_pow_pi_poissonMeasure {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (z : ι → 𝕜) :
    ∫ k, ∏ i, z i ^ k i ∂Measure.pi (fun i ↦ poissonMeasure (r i)) =
      NormedSpace.exp (∑ i, ((r i : ℝ) : 𝕜) * (z i - 1)) := by
  rw [integral_fintype_prod_eq_prod (fun i (k : ℕ) ↦ z i ^ k), NormedSpace.exp_sum]
  simp only [integral_pow_poissonMeasure]

end TauCeti.Probability
