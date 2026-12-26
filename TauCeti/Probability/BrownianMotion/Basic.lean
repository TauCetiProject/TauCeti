/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Distributions.Gaussian.Affine
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.HasLaw

/-!
# Basic properties of real Brownian motion

Basic unfiltered properties of a standard real pre-Brownian motion
(`ProbabilityTheory.IsPreBrownianReal`):

* any measure supporting a pre-Brownian motion assigns zero mass to every singleton
  (`MeasureTheory.NullSingletonClass`), since evaluation at time `1` has the nondegenerate
  Gaussian law `gaussianReal 0 1`;
* a linear combination `∑ i, a i * B (t i)` has the centred Gaussian law of variance
  `∑ i, j, a i * a j * min (t i) (t j)`;
* the increments along nondecreasing dates are independent and centred Gaussian, with the lengths of
  the time intervals as variances;
* every even moment `(B s - B t) ^ (2 * m)` of a pre-Brownian increment equals
  `(2 * m - 1)‼ * dist s t ^ m`, regardless of the order of `s` and `t`;
* the values at finitely many times of `σ B`, for a pre-Brownian motion `B` and a real `σ`, form a
  centred Gaussian vector with covariance matrix `σ² (min s t)`, including `σ = 0`.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.nullSingletonClass`: any measure supporting a pre-Brownian
  motion assigns zero mass to singletons.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_sum_mul`: the law of a linear combination of values.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_increments`: the joint law of finitely many
  increments.
* `ProbabilityTheory.IsPreBrownianReal.integral_pow_two_mul_sub`: even moments of pre-Brownian
  increments in either time order.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_toLp`,
  `ProbabilityTheory.IsPreBrownianReal.hasLaw_toLp_const_mul`: the finite-dimensional laws of `B`
  and of `σ B`, as laws on Euclidean space.
-/

public section

open MeasureTheory
open scoped Nat NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Any measure supporting a pre-Brownian motion assigns zero mass to every single sample point. -/
theorem IsPreBrownianReal.nullSingletonClass (hB : IsPreBrownianReal B P) :
    NullSingletonClass P where
  measure_singleton ω := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact (hB.hasLaw_eval 1).measure_singleton_eq_zero ω

/-- A linear combination `∑ i ∈ s, a i * B (t i)` of values of a pre-Brownian motion is a centred
Gaussian random variable, of variance `∑ i, j ∈ s, a i * a j * min (t i) (t j)`. -/
theorem IsPreBrownianReal.hasLaw_sum_mul (hB : IsPreBrownianReal B P) {κ : Type*}
    (s : Finset κ) (a : κ → ℝ) (t : κ → ℝ≥0) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * B (t i) ω)
      (gaussianReal 0 (∑ i ∈ s, ∑ j ∈ s, a i * a j * min (t i) (t j) : ℝ).toNNReal) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hint (i : κ) : MemLp (fun ω ↦ a i * B (t i) ω) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval (t i)).memLp_two.const_mul (a i)
  have hG : HasGaussianLaw (fun ω ↦ ∑ i ∈ s, a i * B (t i) ω) P := by
    have h := (((hB.isGaussianProcess.comp_right t).smul a).hasGaussianLaw_sum (I := s))
    simpa [Finset.sum_fn] using h
  refine ⟨hG.aemeasurable, hG.map_eq_gaussianReal.trans ?_⟩
  congr 1
  · rw [integral_finsetSum _ fun i _ ↦ (hint i).integrable one_le_two]
    simp [integral_const_mul, hB.integral_eval]
  · rw [variance_fun_sum' fun i _ ↦ hint i]
    simp [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval, mul_assoc,
      mul_left_comm]

/-- **Independent Gaussian increments.** The increments of a pre-Brownian motion along nondecreasing
dates `t 0 ≤ ⋯ ≤ t n` have as their joint law the product of the centred Gaussian laws whose
variances are the lengths `t (i + 1) - t i`. Dates may repeat. -/
theorem IsPreBrownianReal.hasLaw_increments (hB : IsPreBrownianReal B P) {n : ℕ}
    {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    HasLaw (fun ω (i : Fin n) ↦ B (t i.succ) ω - B (t i.castSucc) ω)
      (Measure.pi fun i ↦ gaussianReal 0 (t i.succ - t i.castSucc)) P :=
  (hB.hasIndepIncrements n t ht).hasLaw_pi fun i ↦ hB.hasLaw_sub_of_le (ht i.castSucc_le_succ)

/-- Every even moment `(B s - B t) ^ (2 m)` of a pre-Brownian increment equals
`(2 m - 1)‼ * dist s t ^ m`, regardless of the order of `s` and `t`. -/
theorem IsPreBrownianReal.integral_pow_two_mul_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0)
    (m : ℕ) :
    ∫ ω, (B s ω - B t ω) ^ (2 * m) ∂P = (2 * m - 1 : ℕ)‼ * dist s t ^ m := by
  have h := (hB.hasLaw_sub s t).integral_comp (f := fun x : ℝ ↦ x ^ (2 * m)) (by fun_prop)
  have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (nnDist s t) m
  simp only [sub_zero, coe_nnDist] at hm
  simpa only [Function.comp_apply, Pi.sub_apply, mul_comm] using h.trans hm

/-- The values of a pre-Brownian motion at the times of a finite set `J`, as a vector of Euclidean
space, have the centred Gaussian law with covariance matrix `(min s t)`. -/
theorem IsPreBrownianReal.hasLaw_toLp (hB : IsPreBrownianReal B P) (J : Finset ℝ≥0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun t : J ↦ B t ω)
      (multivariateGaussian 0 (BrownianReal.covMatrix J)) P :=
  (BrownianReal.measurePreserving_toLp_projectiveFamily J).hasLaw.comp (hB.hasLaw J)

/-- For a pre-Brownian motion `B` and a real `σ`, the values of `σ B` at the times of a finite set
`J`, as a vector of Euclidean space, have the centred Gaussian law with covariance matrix
`σ ^ 2 • (min s t)`. For `σ = 0` this is the point mass at `0`. -/
theorem IsPreBrownianReal.hasLaw_toLp_const_mul (hB : IsPreBrownianReal B P) (σ : ℝ)
    (J : Finset ℝ≥0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun t : J ↦ σ * B t ω)
      (multivariateGaussian 0 (σ ^ 2 • BrownianReal.covMatrix J)) P := by
  have h := (hB.hasLaw_toLp J).add_smul_multivariateGaussian 0 σ
  simp only [zero_add, smul_zero] at h
  exact h.congr (.of_forall fun ω ↦ by ext t; simp)

end ProbabilityTheory
