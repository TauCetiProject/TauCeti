/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance

/-!
# Covariances of continuous linear functionals

Let `X` be a square-integrable random variable with values in a real Banach space `E` and let `Y`
be a square-integrable real random variable. The covariance of `L X` with `Y`, for a continuous
linear functional `L` of `E`, is the value of `L` at one vector of `E` that does not depend on
`L`, the Bochner integral `∫ (Y - 𝔼[Y]) • (X - 𝔼[X])`. For a random continuous function on a
compact space this vector is the function `t ↦ cov[X t, Y]`, which is therefore continuous.

## Main results

* `ProbabilityTheory.covariance_strongDual_left`: if `X` and `Y` are square integrable, the
  covariance of `L X` with `Y` is `L (∫ (Y - 𝔼[Y]) • (X - 𝔼[X]))`.
* `ContinuousMap.continuous_covariance_apply`: the covariance of the values of a
  square-integrable random continuous function with a square-integrable variable is continuous.

## References

* N. N. Vakhania, V. I. Tarieladze, S. A. Chobanyan, *Probability Distributions on Banach Spaces*,
  Chapter III.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ContinuousMap

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}

/-- Let `X` be a random vector and `Y` a real random variable, both square integrable. The
covariance of `L X` with `Y`, for a continuous linear functional `L`, is the value of `L` at the
vector `∫ (Y - 𝔼[Y]) • (X - 𝔼[X])`. -/
theorem ProbabilityTheory.covariance_strongDual_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (L : StrongDual ℝ E) :
    cov[fun ω ↦ L (X ω), Y; P] = L (∫ ω, (Y ω - P[Y]) • (X ω - P[X]) ∂P) := by
  have hint : Integrable (fun ω ↦ (Y ω - P[Y]) • (X ω - P[X])) P :=
    memLp_one_iff_integrable.1 ((hY.sub (memLp_const _)).smul (hX.sub (memLp_const _)))
  rw [← L.integral_comp_comm hint, covariance, L.integral_comp_comm (hX.integrable one_le_two)]
  simp only [map_smul, map_sub, smul_eq_mul, mul_comm]

/-- The covariance of the value at `t` of a square-integrable random continuous function with a
square-integrable variable depends continuously on `t`. -/
theorem ContinuousMap.continuous_covariance_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {X : Ω → C(K, ℝ)} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Continuous fun t ↦ cov[fun ω ↦ X ω t, Y; P] := by
  have h (t : K) := ProbabilityTheory.covariance_strongDual_left hX hY (evalCLM ℝ t)
  simp only [evalCLM_apply] at h
  simpa only [h] using (∫ ω, (Y ω - P[Y]) • (X ω - P[X]) ∂P).continuous
