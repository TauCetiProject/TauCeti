/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.MonteCarlo.Antithetic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.LogUniform.Basic
import TauCeti.Probability.Distributions.Uniform.Affine

/-!
# Checks for antithetic variates

The law is uniform on `[0, 1]`, or on the cube `[0, 1]^ι`, and the antithetic point is the
reflection `x ↦ 1 - x`.

* On the cube, the antithetic pair of a monotone square-integrable `f` has variance at most
  `Var(f) / 2`.
* For `f x = x`, `Var(f) = 1/12` and `Cov(f, f ∘ S) = -1/12`: the antithetic pair is the constant
  `1/2` and has variance `0`. The covariance also shows that both functions in Harris's inequality
  have to be increasing: `x ↦ 1 - x` is not.
* For `f x = exp x`, `Var(f) = (e ^ 2 - 1) / 2 - (e - 1) ^ 2 ≈ 0.24204` and
  `Cov(f, f ∘ S) = e - (e - 1) ^ 2 ≈ -0.23421`. The antithetic pair has variance
  `((e ^ 2 - 1) + 2 e) / 4 - (e - 1) ^ 2 ≈ 0.0039125`.
* For `f x = (x - 1/2) ^ 2`, which is not monotone, `f ∘ S = f`, and the antithetic pair has
  variance `Var(f) = 1/180`, twice the bound `Var(f) / 2`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.Antithetic

/-- **The uniform cube.** For a monotone square-integrable function on the cube `[0, 1]^ι`, the
reflection `x ↦ 1 - x` gives a nonpositive covariance and an antithetic pair of variance at most
`Var(f) / 2`. -/
example {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : Monotone f)
    (hf2 : MemLp f 2 (Measure.pi fun _ ↦ uniformMeasure 0 1)) :
    cov[f, fun x ↦ f fun i ↦ 1 - x i; Measure.pi fun _ ↦ uniformMeasure 0 1] ≤ 0 ∧
      Var[fun x ↦ (f x + f fun i ↦ 1 - x i) / 2; Measure.pi fun _ ↦ uniformMeasure 0 1] ≤
        Var[f; Measure.pi fun _ ↦ uniformMeasure 0 1] / 2 :=
  variance_antithetic_le _ (T := fun _ x ↦ 1 - x) (fun _ _ _ h ↦ sub_le_sub_left h 1)
    (fun _ ↦ by simpa using measurePreserving_add_sub_uniformMeasure 0 1) hf hf2

/-! ### The identity -/

/-- `Cov(f, f ∘ S) = -1/12` for `f x = x`. -/
example : cov[fun x ↦ x, fun x ↦ 1 - x; uniformMeasure 0 1] = -1 / 12 := by
  rw [covariance_const_sub_right
      ((memLp_uniformMeasure_of_continuous continuous_id' 2).integrable one_le_two),
    covariance_self aemeasurable_id', ← Function.id_def, variance_id_uniformMeasure zero_le_one]
  norm_num

/-- The antithetic pair of `f x = x` is the constant `1/2`. -/
example : Var[fun x ↦ (x + (1 - x)) / 2; uniformMeasure 0 1] = 0 := by
  rw [show (fun x : ℝ ↦ (x + (1 - x)) / 2) = fun _ ↦ 1 / 2 by ext; ring]
  simp [variance_eq_integral aemeasurable_const]

/-! ### The exponential -/

/-- The variance of `exp` under the uniform law on `[0, 1]` is `(e ^ 2 - 1) / 2 - (e - 1) ^ 2`. -/
theorem variance_exp_uniform :
    Var[Real.exp; uniformMeasure 0 1] = (Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 := by
  -- The image of the uniform law under `exp` is the log-uniform law on `(1, e]`.
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have h := variance_id_logUniformMeasure one_pos h1
  rw [logUniformMeasure_of_pos one_pos h1, variance_id_map Real.measurable_exp.aemeasurable] at h
  simpa using h

/-- The covariance of `exp x` and `exp (1 - x)` under the uniform law on `[0, 1]` is
`e - (e - 1) ^ 2`. -/
theorem covariance_exp_uniform :
    cov[Real.exp, fun x ↦ Real.exp (1 - x); uniformMeasure 0 1] =
      Real.exp 1 - (Real.exp 1 - 1) ^ 2 := by
  have h (x : ℝ) : Real.exp x * Real.exp (1 - x) = Real.exp 1 := by
    rw [← Real.exp_add, add_sub_cancel]
  have h' : ∫ x in (0 : ℝ)..1, Real.exp (1 - x) = Real.exp 1 - 1 := by
    rw [intervalIntegral.integral_comp_sub_left Real.exp 1, integral_exp]
    simp
  rw [covariance_eq_sub (memLp_uniformMeasure_of_continuous Real.continuous_exp 2)
    (memLp_uniformMeasure_of_continuous (by fun_prop) 2)]
  simp only [Pi.mul_apply, h, integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    h', integral_exp, Real.exp_zero]
  simp
  ring

/-- The variance of the antithetic pair of the exponential function. -/
example : Var[fun x ↦ (Real.exp x + Real.exp (1 - x)) / 2; uniformMeasure 0 1] =
    ((Real.exp 1 ^ 2 - 1) + 2 * Real.exp 1) / 4 - (Real.exp 1 - 1) ^ 2 := by
  rw [variance_add_comp_div_two (by simpa using measurePreserving_add_sub_uniformMeasure 0 1)
    (memLp_uniformMeasure_of_continuous Real.continuous_exp 2), variance_exp_uniform,
    covariance_exp_uniform]
  ring

/-! ### A function that is not monotone -/

/-- For `f x = (x - 1/2) ^ 2` the antithetic pair has variance `Var(f) = 1/180`: without
monotonicity the bound `Var(f) / 2` fails. -/
example :
    Var[fun x ↦ ((x - 1 / 2) ^ 2 + ((1 - x) - 1 / 2) ^ 2) / 2; uniformMeasure 0 1] = 1 / 180 ∧
    Var[fun x ↦ (x - 1 / 2) ^ 2; uniformMeasure 0 1] = 1 / 180 := by
  have h : Var[fun x ↦ (x - 1 / 2) ^ 2; uniformMeasure 0 1] = 1 / 180 := by
    rw [variance_eq_sub (memLp_uniformMeasure_of_continuous (by fun_prop) 2)]
    simp only [Pi.pow_apply, integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
      ← pow_mul]
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2),
      intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * 2)), integral_pow, integral_pow]
    norm_num
  refine ⟨?_, h⟩
  rw [← h]
  congr 1
  ext x
  ring

end TauCeti.Examples.Antithetic
