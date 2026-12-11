/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Gaussian.Stein.Characterization
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# Checks for Stein's characterization of the standard normal law

Let `γ = gaussianReal 0 1`. By `TauCeti.Probability.eq_gaussianReal_iff_integral_stein`, a
probability law `μ` on `ℝ` is `γ` exactly when `∫ (f′(x) - x f(x)) dμ(x) = 0` for every
compactly supported `C¹` function `f`. This file evaluates that integral for the single test
function `f(x) = x (1 - x²)²` on `[-1, 1]`, extended by `0` (`steinTestFunction`), which is `C¹`
with compact support and has `f′(0) = 1`.

* The unit mass at `0`: the integral is `f′(0) = 1`.
* The centred normal law `N(0, v)`: Gaussian integration by parts gives `(1 - v) E f′(X)`, and
  `E f′(X) > 0` for every `v`, so the integral is nonzero exactly when `v ≠ 1`. Its sign is that
  of `1 - v`: negative for `v = 4`, positive for `v = 1/4`.
* The uniform law on `[-√3, √3]`, which is centred with variance `1` like `γ`: the integral is
  `-8 / (105 √3) ≈ -0.04399`. So the condition sees more than the first two moments, and the law
  is not `γ`.
* The law with masses `1/2` at `±1`: the integral vanishes, since `f` and `f′` vanish at `±1`,
  although the law is not `γ`. One test function does not suffice; the characterization uses
  every admissible `f`.
-/

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal

public section

namespace TauCeti.Examples.SteinCharacterization

/-- The test function `x (1 - x²)²` on `[-1, 1]`, extended by `0`, written as
`x (max (1 - x²) 0)²`. -/
noncomputable def steinTestFunction (x : ℝ) : ℝ := x * max (1 - x ^ 2) 0 ^ 2

/-- The derivative of the test function: `(1 - x²)(1 - 5 x²)` on `[-1, 1]` and `0` outside. -/
theorem hasDerivAt_steinTestFunction (x : ℝ) :
    HasDerivAt steinTestFunction (max (1 - x ^ 2) 0 * (max (1 - x ^ 2) 0 - 4 * x ^ 2)) x := by
  have h := ((hasDerivAt_pow 2 x).const_sub 1).max_zero_pow (n := 2) (by norm_num)
  convert (hasDerivAt_id' x).fun_mul h using 1
  · exact funext fun y => by rw [steinTestFunction]
  · norm_num
    ring

/-- The derivative of the test function, as a function. -/
theorem deriv_steinTestFunction :
    deriv steinTestFunction = fun x => max (1 - x ^ 2) 0 * (max (1 - x ^ 2) 0 - 4 * x ^ 2) :=
  funext fun x => (hasDerivAt_steinTestFunction x).deriv

/-- The test function is continuously differentiable. -/
theorem contDiff_steinTestFunction : ContDiff ℝ 1 steinTestFunction :=
  contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_steinTestFunction x).differentiableAt,
    by rw [deriv_steinTestFunction]; fun_prop⟩

/-- The test function vanishes outside `(-1, 1)`. -/
theorem steinTestFunction_eq_zero {x : ℝ} (hx : 1 ≤ x ^ 2) : steinTestFunction x = 0 := by
  rw [steinTestFunction, max_eq_right (by linarith)]
  simp

/-- The test function has compact support, contained in `[-1, 1]`. -/
theorem hasCompactSupport_steinTestFunction : HasCompactSupport steinTestFunction := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_
  have h : 1 < |x| := by
    by_contra h'
    exact hx (abs_le.1 (not_lt.1 h'))
  exact steinTestFunction_eq_zero (one_lt_sq_iff_one_lt_abs x |>.2 h).le

/-- `x f(x) = x² (1 - x²)²` is nonnegative. -/
private theorem mul_steinTestFunction_nonneg (x : ℝ) : 0 ≤ x * steinTestFunction x := by
  rw [steinTestFunction, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg x) (sq_nonneg _)

/-- **The unit mass at `0`.** The integral of the Stein operator is `f′(0) = 1`. -/
example : ∫ x, (deriv steinTestFunction x - x * steinTestFunction x) ∂Measure.dirac 0 = 1 := by
  simp [deriv_steinTestFunction]

private theorem continuous_mul_steinTestFunction : Continuous fun x => x * steinTestFunction x := by
  have := contDiff_steinTestFunction.continuous
  fun_prop

private theorem continuous_deriv_steinTestFunction : Continuous (deriv steinTestFunction) :=
  contDiff_steinTestFunction.continuous_deriv le_rfl

/-- **Gaussian integration by parts for the test function**: `E[X f(X)] = v E f′(X)` for
`X ∼ N(0, v)`. -/
private theorem integral_mul_steinTestFunction_gaussianReal (v : ℝ≥0) :
    ∫ x, x * steinTestFunction x ∂gaussianReal 0 v =
      v * ∫ x, deriv steinTestFunction x ∂gaussianReal 0 v := by
  have hxf : Integrable (fun x => (x - 0) * steinTestFunction x) (gaussianReal 0 v) := by
    simpa using continuous_mul_steinTestFunction
      |>.integrable_of_hasCompactSupport hasCompactSupport_steinTestFunction.mul_left
  have hdf : Integrable (deriv steinTestFunction) (gaussianReal 0 v) :=
    continuous_deriv_steinTestFunction.integrable_of_hasCompactSupport
      hasCompactSupport_steinTestFunction.deriv
  simpa using integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 v steinTestFunction
    (contDiff_steinTestFunction.differentiable one_ne_zero) hxf hdf

/-- Against every centred normal law, `E f′(X) > 0`: at `v = 0` it is `f′(0) = 1`, and for
`v ≠ 0` it is `E[X f(X)] / v`, the mean of a nonnegative continuous function that is positive at
`1/2`. -/
private theorem integral_deriv_steinTestFunction_pos (v : ℝ≥0) :
    0 < ∫ x, deriv steinTestFunction x ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var, deriv_steinTestFunction]
  have : (gaussianReal 0 v).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  have hxf : 0 < ∫ x, x * steinTestFunction x ∂gaussianReal 0 v :=
    continuous_mul_steinTestFunction
      |>.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hasCompactSupport_steinTestFunction.mul_left mul_steinTestFunction_nonneg
      (x := 1 / 2) (by norm_num [steinTestFunction])
  rw [integral_mul_steinTestFunction_gaussianReal] at hxf
  exact pos_of_mul_pos_right hxf v.coe_nonneg

/-- **Centred normal laws.** Against `N(0, v)` the integral of the Stein operator is
`(1 - v) E f′(X)` with `E f′(X) > 0`, so its sign is that of `1 - v`: it vanishes only for the
standard normal law. -/
example (v : ℝ≥0) :
    ∫ x, (deriv steinTestFunction x - x * steinTestFunction x) ∂gaussianReal 0 v =
        (1 - v) * ∫ x, deriv steinTestFunction x ∂gaussianReal 0 v ∧
      SignType.sign (∫ x, (deriv steinTestFunction x - x * steinTestFunction x)
        ∂gaussianReal 0 v) = SignType.sign (1 - (v : ℝ)) := by
  have hdf : Integrable (deriv steinTestFunction) (gaussianReal 0 v) :=
    continuous_deriv_steinTestFunction.integrable_of_hasCompactSupport
      hasCompactSupport_steinTestFunction.deriv
  have hxf : Integrable (fun x => x * steinTestFunction x) (gaussianReal 0 v) :=
    continuous_mul_steinTestFunction.integrable_of_hasCompactSupport
      hasCompactSupport_steinTestFunction.mul_left
  have h : ∫ x, (deriv steinTestFunction x - x * steinTestFunction x) ∂gaussianReal 0 v =
      (1 - v) * ∫ x, deriv steinTestFunction x ∂gaussianReal 0 v := by
    rw [integral_sub hdf hxf, integral_mul_steinTestFunction_gaussianReal]
    ring
  refine ⟨h, ?_⟩
  rw [h, sign_mul, sign_pos (integral_deriv_steinTestFunction_pos v), mul_one]

/-- **The law with masses `1/2` at `±1`.** It is centred with variance `1` and is not `γ`, but the
integral of the Stein operator vanishes, since `f` and `f′` vanish at `±1`: one test function does
not suffice. -/
example : ∫ x, (deriv steinTestFunction x - x * steinTestFunction x) ∂rademacherMeasure = 0 ∧
    ∫ x, x ∂rademacherMeasure = 0 ∧ variance id rademacherMeasure = 1 ∧
    rademacherMeasure ≠ gaussianReal 0 1 := by
  refine ⟨?_, integral_id_rademacherMeasure, variance_id_rademacherMeasure, fun h => ?_⟩
  · rw [integral_rademacherMeasure, deriv_steinTestFunction,
      steinTestFunction_eq_zero (by norm_num), steinTestFunction_eq_zero (by norm_num)]
    norm_num
  · have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h1 := congrArg (· {(1 : ℝ)}) h
    simp at h1

/-- The uniform law on `[-√3, √3]`: Lebesgue measure conditioned on that interval, the law of a
uniform variable in Mathlib's sense (`MeasureTheory.pdf.IsUniform.cond`). -/
noncomputable def uniformLaw : Measure ℝ := ProbabilityTheory.cond volume (Icc (-√3) √3)

/-- Integration against the uniform law on `[-√3, √3]` is the average over that interval. -/
private theorem integral_uniformLaw (g : ℝ → ℝ) :
    ∫ x, g x ∂uniformLaw = (2 * √3)⁻¹ * ∫ x in -√3..√3, g x := by
  have h3 : 0 ≤ √3 := sqrt_nonneg 3
  rw [uniformLaw, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc,
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring_nf

/-- `∫_{-√3}^{√3} x f(x) dx = ∫_{-1}^{1} x² (1 - x²)² dx = 16/105`. -/
private theorem integral_mul_steinTestFunction :
    ∫ x in -√3..√3, x * steinTestFunction x = 16 / 105 := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x => x * steinTestFunction x) volume a b :=
    continuous_mul_steinTestFunction.intervalIntegrable a b
  have h3 : 1 ≤ √3 := by rw [one_le_sqrt]; norm_num
  -- outside `[-1, 1]` the integrand vanishes
  have hout (a b : ℝ) (h : ∀ x ∈ uIcc a b, 1 ≤ x ^ 2) :
      ∫ x in a..b, x * steinTestFunction x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => by
      simp [steinTestFunction_eq_zero (h x hx)]]
    simp
  -- on `[-1, 1]` it is the polynomial `x² - 2x⁴ + x⁶`
  have hin : ∫ x in (-1 : ℝ)..1, x * steinTestFunction x = 16 / 105 := by
    have hF (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3 / 3 - 2 * x ^ 5 / 5 + x ^ 7 / 7)
        (x * (x * (1 - x ^ 2) ^ 2)) x := by
      convert (((hasDerivAt_pow 3 x).div_const 3).sub
        (((hasDerivAt_pow 5 x).const_mul 2).div_const 5)).add
          ((hasDerivAt_pow 7 x).div_const 7) using 1
      push_cast
      ring
    rw [intervalIntegral.integral_congr (g := fun x => x * (x * (1 - x ^ 2) ^ 2)) fun x hx => by
        rw [uIcc_of_le (by norm_num), mem_Icc] at hx
        have : x ^ 2 ≤ 1 := by nlinarith
        simp only [steinTestFunction, max_eq_left (sub_nonneg.2 this)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
        ((by fun_prop : Continuous fun x : ℝ => x * (x * (1 - x ^ 2) ^ 2)).intervalIntegrable _ _)]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-1)) (hi (-1) √3),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 1) (hi 1 √3), hin,
    hout (-√3) (-1) fun x hx => ?_, hout 1 √3 fun x hx => ?_]
  · ring
  · rw [uIcc_of_le (by linarith), mem_Icc] at hx
    nlinarith
  · rw [uIcc_of_le (by linarith), mem_Icc] at hx
    nlinarith

/-- **The uniform law on `[-√3, √3]`.** It is centred with variance `1`, like `γ`, but the
integral of the Stein operator is `-8 / (105 √3) ≈ -0.04399`, so by Stein's characterization it is
not `γ`. -/
example : ∫ x, x ∂uniformLaw = 0 ∧ ∫ x, x ^ 2 ∂uniformLaw = 1 ∧
    ∫ x, (deriv steinTestFunction x - x * steinTestFunction x) ∂uniformLaw = -8 / (105 * √3) ∧
    uniformLaw ≠ gaussianReal 0 1 := by
  have h33 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, sq_sqrt (by norm_num)]
  -- `f′` integrates to `f(√3) - f(-√3) = 0`
  have hd : ∫ x in -√3..√3, deriv steinTestFunction x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
        ((contDiff_steinTestFunction.differentiable one_ne_zero) x).hasDerivAt)
        (continuous_deriv_steinTestFunction.intervalIntegrable _ _),
      steinTestFunction_eq_zero (by norm_num), steinTestFunction_eq_zero (by norm_num), sub_zero]
  have hS : ∫ x, (deriv steinTestFunction x - x * steinTestFunction x) ∂uniformLaw =
      -8 / (105 * √3) := by
    rw [integral_uniformLaw, intervalIntegral.integral_sub
      (continuous_deriv_steinTestFunction.intervalIntegrable _ _)
      (continuous_mul_steinTestFunction.intervalIntegrable _ _), hd,
      integral_mul_steinTestFunction]
    field_simp
    ring
  refine ⟨?_, ?_, hS, fun h => ?_⟩
  · rw [integral_uniformLaw, integral_id]
    simp
  · rw [integral_uniformLaw, integral_pow]
    field_simp
    rw [neg_pow, h33]
    ring
  · have h0 := (eq_gaussianReal_iff_integral_stein (gaussianReal 0 1)).1 rfl steinTestFunction
      contDiff_steinTestFunction hasCompactSupport_steinTestFunction
    rw [← h, hS] at h0
    exact (div_ne_zero (by norm_num) (by positivity)) h0

end TauCeti.Examples.SteinCharacterization
