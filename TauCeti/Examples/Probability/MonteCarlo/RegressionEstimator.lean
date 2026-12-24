/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.MonteCarlo.RegressionEstimator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The regression estimator for the exponential of a uniform variable

The integral `∫₀¹ eᵘ du = e - 1` is estimated from independent uniform samples `Uᵢ`, with the
sample `Uᵢ` itself as control. The plain average has asymptotic variance
`Var e^U = (e² - 1)/2 - (e - 1)² ≈ 0.2420`. The regression estimator with the estimated coefficient
has `Var e^U - 12 Cov(e^U, U)² = (e² - 1)/2 - (e - 1)² - 3 (3 - e)² ≈ 0.0039`, about sixty times
less.

We also check that the estimate is exact, at every finite sample size, for an integrand which is
an affine function of the control, as soon as the control takes two values on the sample.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

/-- The uniform law on `[0, 1]`. -/
local notation "𝒰" => (volume.restrict (Ioc (0 : ℝ) 1) : Measure ℝ)

private instance : IsProbabilityMeasure 𝒰 := ⟨by simp⟩

private theorem integral_uniform (g : ℝ → ℝ) : ∫ x, g x ∂𝒰 = ∫ x in (0 : ℝ)..1, g x :=
  (intervalIntegral.integral_of_le zero_le_one).symm

private theorem memLp_uniform {g : ℝ → ℝ} (hg : Continuous g) : MemLp g 2 𝒰 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 1))
  exact .of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hC x (Ioc_subset_Icc_self hx))

/-- The variance of `e^U` for `U` uniform on `[0, 1]`. -/
theorem variance_exp_uniform :
    variance Real.exp 𝒰 = (Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 := by
  have hm := memLp_uniform Real.continuous_exp
  have h2 : ∫ x in (0 : ℝ)..1, (Real.exp * Real.exp) x = (Real.exp 1 ^ 2 - 1) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.exp x ^ 2 / 2)
      (fun x _ ↦ (((Real.hasDerivAt_exp x).pow 2).div_const 2).congr_deriv (by
        simp only [Pi.mul_apply]; push_cast; ring))
      ((Real.continuous_exp.mul Real.continuous_exp).intervalIntegrable _ _), Real.exp_zero]
    ring
  rw [← covariance_self hm.aemeasurable, covariance_eq_sub hm hm, integral_uniform,
    integral_uniform, h2, integral_exp, Real.exp_zero]
  ring

/-- The variance of a uniform variable on `[0, 1]`. -/
theorem variance_id_uniform : variance id 𝒰 = 1 / 12 := by
  have hm := memLp_uniform continuous_id
  have h2 : ∫ x in (0 : ℝ)..1, (id * id : ℝ → ℝ) x = 1 / 3 := by
    rw [show (id * id : ℝ → ℝ) = fun x ↦ x ^ 2 from funext fun x ↦ (sq x).symm, integral_pow]
    norm_num
  have h1 : ∫ x in (0 : ℝ)..1, (id x : ℝ) = 1 / 2 := by
    simp only [id, integral_id]
    norm_num
  rw [← covariance_self hm.aemeasurable, covariance_eq_sub hm hm, integral_uniform,
    integral_uniform, h2, h1]
  norm_num

/-- The covariance of `e^U` and `U` for `U` uniform on `[0, 1]`. -/
theorem covariance_exp_id_uniform : covariance Real.exp id 𝒰 = (3 - Real.exp 1) / 2 := by
  have h2 : ∫ x in (0 : ℝ)..1, (Real.exp * (id : ℝ → ℝ)) x = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.exp x * (x - 1))
      (fun x _ ↦ ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id x).sub_const 1)).congr_deriv (by
        simp only [Pi.mul_apply, id]; ring))
      ((Real.continuous_exp.mul continuous_id).intervalIntegrable _ _), Real.exp_zero]
    ring
  have h1 : ∫ x in (0 : ℝ)..1, (id x : ℝ) = 1 / 2 := by
    simp only [id, integral_id]
    norm_num
  rw [covariance_eq_sub (memLp_uniform Real.continuous_exp) (memLp_uniform continuous_id),
    integral_uniform, integral_uniform, integral_uniform, h2, h1, integral_exp, Real.exp_zero]
  ring

/-- **The exponential of a uniform variable, with the variable as control**: the scaled error of
the regression estimator of `e - 1` converges in law to the centered Gaussian of variance
`(e² - 1)/2 - (e - 1)² - 3 (3 - e)²`. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, HasLaw (U i) 𝒰 P) (hindep : iIndepFun U P) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      ((Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 -
        3 * (3 - Real.exp 1) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (regressionEstimator 𝒰 Real.exp id U n ω - (Real.exp 1 - 1)))
      atTop Y (fun _ ↦ P) P' := by
  have h := tendstoInDistribution_regressionEstimator 𝒰 (memLp_uniform Real.continuous_exp)
    (memLp_uniform continuous_id) hU hindep (Y := Y) (P' := P') (by
      rw [variance_exp_uniform, variance_id_uniform, covariance_exp_id_uniform]
      convert hY using 4
      ring)
  rwa [integral_uniform, integral_exp, Real.exp_zero] at h

/-- The asymptotic variance with the control is less than a sixtieth of the variance `Var e^U` of
the plain average. -/
example : 60 * ((Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 - 3 * (3 - Real.exp 1) ^ 2) <
    variance Real.exp 𝒰 := by
  rw [variance_exp_uniform]
  nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

/-- **An affine function of the control is integrated exactly**: if `f = a + b h` and the control
takes two different values on the sample, then `β̂ₙ = b` and the regression estimator is
`a + b ∫ h dQ`. -/
example {α Ω : Type*} [MeasurableSpace α] (Q : Measure α) (h : α → ℝ) (a b : ℝ) (X : ℕ → Ω → α)
    {n : ℕ} {ω : Ω} {i j : ℕ} (hi : i < n) (hj : j < n) (hij : h (X i ω) ≠ h (X j ω)) :
    regressionEstimator Q (fun x ↦ a + b * h x) h X n ω = a + b * ∫ x, h x ∂Q := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (hi.trans_le' (Nat.zero_le i)).ne'
  have hmean : (n : ℝ)⁻¹ * ∑ k ∈ range n, (a + b * h (X k ω)) =
      a + b * ((n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    field_simp
  have hpos : ∑ k ∈ range n, (h (X k ω) - (n : ℝ)⁻¹ * ∑ l ∈ range n, h (X l ω)) ^ 2 ≠ 0 :=
    fun h0 ↦ by
      have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0
      have h2 := pow_eq_zero_iff two_ne_zero |>.1 (h1 i (Finset.mem_range.2 hi))
      have h3 := pow_eq_zero_iff two_ne_zero |>.1 (h1 j (Finset.mem_range.2 hj))
      exact hij (by linarith)
  have hβ : cvCoeffHat (fun x ↦ a + b * h x) h X n ω = b := by
    rw [cvCoeffHat_def, hmean, div_eq_iff hpos, mul_sum (range n)
      (fun k ↦ (h (X k ω) - (n : ℝ)⁻¹ * ∑ l ∈ range n, h (X l ω)) ^ 2)]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [regressionEstimator_def, hβ, hmean]
  ring

end TauCeti
