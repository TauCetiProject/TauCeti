/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Algebra.Polynomial.SumIteratedDerivative
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of a polynomial against the exponential weight

For a polynomial `p` with real or complex coefficients, `p(t) e⁻ᵗ` is integrable on `(0, ∞)` and
its integral is the value at `0` of `p + p' + p'' + ⋯`, that is `∑ᵢ i! pᵢ`.

## Main results

* `Polynomial.integrableOn_eval_mul_exp_neg_Ioi`: the integrability.
* `Polynomial.integral_eval_mul_exp_neg_Ioi`: the integral, as `(sumIDeriv p)(0)`.
* `Polynomial.integral_eval_add_mul_exp_neg_Ioi`: its translate,
  `∫₀^∞ p(t + a) e⁻ᵗ dt = (sumIDeriv p)(a)`.
* `TauCeti.three_pow_mul_integral_pow_mul_one_sub_pow_mul_exp_le_integral_Ioi` compares the
  two weighted integrals in Braess, *Nonlinear Approximation Theory*, Ch. V, (5.19), p. 144.
-/

public section

open MeasureTheory Set

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A monomial times `e⁻ᵗ` is integrable on `(0, ∞)`. -/
private theorem integrableOn_coeff_mul_pow_mul_exp_neg_Ioi (a : 𝕜) (n : ℕ) :
    Integrable (fun t : ℝ ↦ a * ((t ^ n * Real.exp (-t) : ℝ) : 𝕜)) (volume.restrict (Ioi 0)) := by
  simpa using (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).ofReal.const_mul a

/-- The value of `p(t) e⁻ᵗ` as a sum over the coefficients. -/
private theorem eval_mul_exp_neg_eq_sum (p : 𝕜[X]) (t : ℝ) :
    p.eval (t : 𝕜) * (Real.exp (-t) : 𝕜) = ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * ((t ^ i * Real.exp (-t) : ℝ) : 𝕜) := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- A polynomial times `e⁻ᵗ` is integrable on `(0, ∞)`. -/
theorem integrableOn_eval_mul_exp_neg_Ioi (p : 𝕜[X]) :
    IntegrableOn (fun t : ℝ ↦ p.eval (t : 𝕜) * (Real.exp (-t) : 𝕜)) (Ioi 0) := by
  simp only [eval_mul_exp_neg_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrableOn_coeff_mul_pow_mul_exp_neg_Ioi _ i

/-- The integral of `p(t) e⁻ᵗ` over `(0, ∞)` is the value of `p + p' + p'' + ⋯` at `0`. -/
theorem integral_eval_mul_exp_neg_Ioi (p : 𝕜[X]) :
    ∫ t in Ioi (0 : ℝ), p.eval (t : 𝕜) * (Real.exp (-t) : 𝕜) = (sumIDeriv p).eval 0 := by
  simp only [eval_mul_exp_neg_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrableOn_coeff_mul_pow_mul_exp_neg_Ioi _ i,
    eval_zero_sumIDeriv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := TauCeti.integral_pow_mul_exp_neg_mul_Ioi i one_pos
  simp only [one_mul, one_pow, div_one] at h
  rw [integral_const_mul, integral_ofReal, h, RCLike.ofReal_natCast, nsmul_eq_mul]
  ring

/-- The integral of `p(t + a) e⁻ᵗ` over `(0, ∞)` is the value of `p + p' + p'' + ⋯` at `a`. -/
theorem integral_eval_add_mul_exp_neg_Ioi (p : 𝕜[X]) (a : 𝕜) :
    ∫ t in Ioi (0 : ℝ), p.eval ((t : 𝕜) + a) * (Real.exp (-t) : 𝕜) = (sumIDeriv p).eval a := by
  simp only [← taylor_eval]
  rw [integral_eval_mul_exp_neg_Ioi, ← taylor_sumIDeriv, taylor_eval, zero_add]

end Polynomial

namespace TauCeti

open Polynomial

/-- For `0 ≤ u ≤ 1`, `27ᵐ u^(3m) (1 - u)ᵐ ≤ uᵐ (u + 1)^(3m)`. -/
private theorem twenty_seven_pow_mul_pow_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    27 ^ m * (u ^ (3 * m) * (1 - u) ^ m) ≤ u ^ m * (u + 1) ^ (3 * m) := by
  obtain ⟨hu₀, hu₁⟩ := mem_Icc.mp hu
  have hv := sub_nonneg.mpr hu₁
  have hc := twenty_seven_mul_sq_mul_le_two_mul_add_cube hu₀ hv
  rw [show 2 * u + (1 - u) = u + 1 by ring] at hc
  have hpoly : 27 * (u ^ 3 * (1 - u)) ≤ u * (u + 1) ^ 3 := by
    convert mul_le_mul_of_nonneg_left hc hu₀ using 1
    ring
  have h := pow_le_pow_left₀
    (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hu₀ 3) hv)) hpoly m
  rwa [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h

/-- For `x ≥ 0`, `3^(3m) x^(4m + 1) ∫₀¹ u^(3m) (1 - u)ᵐ e^{-ux} du` is at most
`∫₀^∞ (t + x)^(3m) tᵐ e⁻ᵗ dt`. -/
theorem three_pow_mul_integral_pow_mul_one_sub_pow_mul_exp_le_integral_Ioi
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    3 ^ (3 * m) * (x ^ (m + 3 * m + 1) *
        ∫ u in (0 : ℝ)..1, u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x))) ≤
      ∫ t in Ioi (0 : ℝ), (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) := by
  set f : ℝ → ℝ := fun t ↦ (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) with hf
  have hint : IntegrableOn f (Ioi 0) := by
    refine (integrableOn_eval_mul_exp_neg_Ioi (𝕜 := ℝ) ((X + C x) ^ (3 * m) * X ^ m)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp [hf]
  -- the integral over `(0, ∞)` dominates the integral over `[0, x]`
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ f t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have := mem_Ioi.mp ht
      simp only [hf]
      positivity
  have hA := hint.intervalIntegral_le_integral_Ioi hnonneg hx
  -- on `[0, x]`, substitute `t = xu`
  have hB : ∫ t in (0 : ℝ)..x, f t = x * ∫ u in (0 : ℝ)..1, f (x * u) := by
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]
  have hC : 3 ^ (3 * m) * x ^ (m + 3 * m) *
      ∫ u in (0 : ℝ)..1, u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x)) ≤
        ∫ u in (0 : ℝ)..1, f (x * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
    have hfx : f (x * u) = u ^ m * (u + 1) ^ (3 * m) * (x ^ (m + 3 * m) * Real.exp (-(u * x))) := by
      simp only [hf]
      rw [show x * u + x = x * (u + 1) by ring, mul_pow, mul_pow, mul_comm x u]
      ring
    have h27 : (3 : ℝ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
    rw [hfx, h27]
    calc 27 ^ m * x ^ (m + 3 * m) * (u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x))) =
        27 ^ m * (u ^ (3 * m) * (1 - u) ^ m) * (x ^ (m + 3 * m) * Real.exp (-(u * x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (twenty_seven_pow_mul_pow_le hu m) (by positivity)
  calc _ = x * (3 ^ (3 * m) * x ^ (m + 3 * m) *
        ∫ u in (0 : ℝ)..1, u ^ (3 * m) * (1 - u) ^ m * Real.exp (-(u * x))) := by ring
    _ ≤ x * ∫ u in (0 : ℝ)..1, f (x * u) := mul_le_mul_of_nonneg_left hC hx
    _ ≤ _ := hB ▸ hA

end TauCeti
