/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# An exponential response with a uniform control

For a uniform draw on the unit interval, the variance of the controlled response
is an explicit quadratic in the coefficient. Its squared error term identifies
both the optimal coefficient and the exact reduction in variance.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability

namespace TauCeti.Examples

/-- For `X` uniform on `[0, 1]`, the variance of `exp X - b * X` equals the minimum variance
plus the penalty `(b - 6 * (3 - exp 1)) ^ 2 / 12`. -/
theorem uniform_exp_control_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) (b : ℝ) :
    variance (fun ω ↦ exp (X ω) - b * X ω) P =
      (exp 1 ^ 2 - 1) / 2 - (exp 1 - 1) ^ 2 - 3 * (3 - exp 1) ^ 2 +
        (b - 6 * (3 - exp 1)) ^ 2 / 12 := by
  let f := fun x : ℝ ↦ exp x - b * x
  have hf : Continuous f := continuous_exp.sub (continuous_const.mul continuous_id)
  -- Express the response as a composition to apply the variance formula for the pushforward.
  change variance (f ∘ X) P = _
  rw [← variance_map hf.aemeasurable hX.aemeasurable]
  rw [hX.map_eq, variance_eq_integral hf.aemeasurable]
  have hmean : (∫ x, f x ∂uniformMeasure 0 1) = exp 1 - 1 - b / 2 := by
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
    norm_num only [sub_zero, inv_one, one_smul]
    have hd (x : ℝ) : HasDerivAt (fun z : ℝ ↦ exp z - b * z ^ 2 / 2) (f x) x := by
      convert (hasDerivAt_exp x).sub (((hasDerivAt_pow 2 x).const_mul b).div_const 2) using 1
      dsimp [f]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (hf.intervalIntegrable _ _)]
    simp
    ring
  rw [hmean, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  norm_num only [sub_zero, inv_one, one_smul]
  let m := exp 1 - 1 - b / 2
  let F := fun x : ℝ ↦ exp (2 * x) / 2 - 2 * (b * (x - 1) + m) * exp x +
    b ^ 2 * x ^ 3 / 3 + b * m * x ^ 2 + m ^ 2 * x
  have hd (x : ℝ) : HasDerivAt F ((f x - m) ^ 2) x := by
    have h := ((((((hasDerivAt_id x).const_mul 2).exp.div_const 2).sub
      (((((hasDerivAt_id x).sub_const 1).const_mul b).add_const m).const_mul 2 |>.mul
        (hasDerivAt_exp x))).add (((hasDerivAt_pow 3 x).const_mul (b ^ 2)).div_const 3)).add
        ((hasDerivAt_pow 2 x).const_mul (b * m))).add ((hasDerivAt_id x).const_mul (m ^ 2))
    convert h using 1
    · rfl
    dsimp [f]
    rw [two_mul x, exp_add]
    ring
  -- Fold the computed mean back into the integrand before applying the fundamental theorem.
  change (∫ x in (0 : ℝ)..1, (f x - m) ^ 2) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (((hf.sub continuous_const).pow 2).intervalIntegrable _ _)]
  dsimp [F, m]
  simp only [mul_zero, exp_zero, mul_one, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0)]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  ring

/-- For the exponential response, exactly one coefficient attains the optimal variance. -/
theorem uniform_exp_control_optimal_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) (b : ℝ) :
    variance (fun ω ↦ exp (X ω) - b * X ω) P ≤
        variance (fun ω ↦ exp (X ω) - (6 * (3 - exp 1)) * X ω) P ↔
      b = 6 * (3 - exp 1) := by
  rw [uniform_exp_control_variance hX, uniform_exp_control_variance hX]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (b - 6 * (3 - exp 1))]
  · rintro rfl
    exact le_rfl

end TauCeti.Examples
