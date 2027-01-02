/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.Process.Occupation.DiffuseTime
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
* the value of `σ B` at time `t` has centred Gaussian law of variance `σ² t`, including
  `σ = 0` and `t = 0`;
* a pre-Brownian motion spends no time at zero (`TauCeti.DiffuseTime`);
* a linear combination `∑ i, a i * B (t i)` has the centred Gaussian law of variance
  `∑ i, j, a i * a j * min (t i) (t j)`;
* the increments along nondecreasing dates are independent and centred Gaussian, with the lengths of
  the time intervals as variances;
* every even moment `(B s - B t) ^ (2 * m)` of a pre-Brownian increment equals
  `(2 * m - 1)‼ * dist s t ^ m`, regardless of the order of `s` and `t`;
* the values at finitely many times of `σ B`, for a pre-Brownian motion `B` and a real `σ`, form a
  centred Gaussian vector with covariance matrix `σ² (min s t)`, including `σ = 0`;
* the reflection of a pre-Brownian motion after a fixed time is a pre-Brownian motion.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.nullSingletonClass`: any measure supporting a pre-Brownian
  motion assigns zero mass to singletons.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_const_mul_eval`: the marginal law of scaled
  pre-Brownian motion.
* `ProbabilityTheory.IsPreBrownianReal.diffuseTime`: a pre-Brownian motion spends no time at zero.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_sum_mul`: the law of a linear combination of values.
* `ProbabilityTheory.IsPreBrownianReal.hasLaw_increments`: the joint law of finitely many
  increments.
* `ProbabilityTheory.IsPreBrownianReal.integral_pow_two_mul_sub`: even moments of pre-Brownian
  increments in either time order.
* `ProbabilityTheory.IsPreBrownianReal.two_mul_min_sub`: the reflection of `B` after a fixed time.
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

/-- At any time `t`, pre-Brownian motion scaled by `σ` has centred Gaussian law of variance `σ² t`.
The law is the point mass at zero when `σ = 0` or `t = 0`. -/
theorem IsPreBrownianReal.hasLaw_const_mul_eval (hB : IsPreBrownianReal B P) (σ : ℝ) (t : ℝ≥0) :
    HasLaw (fun ω ↦ σ * B t ω) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * t)) P := by
  simpa only [mul_zero] using gaussianReal_const_mul (hB.hasLaw_eval t) σ

/-- A pre-Brownian motion spends no time at zero, since its laws at positive times are nondegenerate
Gaussian laws. -/
theorem IsPreBrownianReal.diffuseTime (hB : IsPreBrownianReal B P) : TauCeti.DiffuseTime B P := by
  refine TauCeti.diffuseTime_iff_ae_ne.2 ?_
  filter_upwards [Measure.ae_ne TauCeti.nnvolume 0] with t ht
  have := nullSingletonClass_gaussianReal (μ := 0) ht
  exact (hB.hasLaw_eval t).ae (p := (· ≠ 0)) (Measure.ae_ne _ 0)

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

/-- **Reflection after a fixed time.** If `B` is a pre-Brownian motion and `u` a time, then the
process which is `B t` for `t ≤ u` and `2 B u - B t` for `t ≥ u` is a pre-Brownian motion. -/
theorem IsPreBrownianReal.two_mul_min_sub (hB : IsPreBrownianReal B P) (u : ℝ≥0) :
    IsPreBrownianReal (fun t ω ↦ 2 * B (min t u) ω - B t ω) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hL (s : ℝ≥0) : MemLp (fun ω ↦ B s ω) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t ↦ ?_) fun s t hst ↦ ?_
  · refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ⟨{min t u, t},
      (2 : ℝ) • ContinuousLinearMap.proj ⟨min t u, by simp⟩ - ContinuousLinearMap.proj ⟨t, by simp⟩,
      fun ω ↦ by simp⟩
  · rw [integral_sub ((hB.integrable_eval _).const_mul 2) (hB.integrable_eval _),
      integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]
  · rw [covariance_fun_sub_fun_sub ((hL _).const_mul 2) (hL _) ((hL _).const_mul 2) (hL _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval]
    have h1 : min (min s u) (min t u) = min s u := min_eq_left (min_le_min_right u hst)
    have h2 : min (min s u) t = min s u := min_eq_left ((min_le_left s u).trans hst)
    have h3 : min s (min t u) = min s u := by rw [← min_assoc, min_eq_left hst]
    rw [h1, h2, h3, min_eq_left hst]
    ring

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
