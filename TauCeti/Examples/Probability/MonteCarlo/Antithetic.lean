/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MonteCarlo.Antithetic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Measure

/-!
# Checks for antithetic variates

The law is uniform on `[0, 1]`, or on the cube `[0, 1]^ι`, and the antithetic point is the
reflection `x ↦ 1 - x`.

* On the cube, the antithetic pair of a monotone square-integrable `f` has variance at most
  `Var(f) / 2`.
* For `f x = x`, `Var(f) = 1/12` and `Cov(f, f ∘ S) = -1/12`: the antithetic pair is the constant
  `1/2` and has variance `0`. The covariance also shows that both functions in Harris's inequality
  have to be increasing: `x ↦ 1 - x` is not.
* For `f x = exp x`, `Var(f) = (e ^ 2 - 1) / 2 - (e - 1) ^ 2 ≈ 0.24204` and the antithetic pair
  has variance `((e ^ 2 - 1) + 2 e) / 4 - (e - 1) ^ 2 ≈ 0.0039125`.
* For `f x = (x - 1/2) ^ 2`, which is not monotone, `f ∘ S = f`, and the antithetic pair has
  variance `Var(f) = 1/180`, twice the bound `Var(f) / 2`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Examples.Antithetic

/-- The uniform law on `[0, 1]`. -/
noncomputable def uniform : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

/-- The reflection `x ↦ 1 - x` preserves the uniform law. -/
theorem measurePreserving_one_sub : MeasurePreserving (fun x : ℝ ↦ 1 - x) uniform uniform :=
  volume.measurePreserving_sub_left_restrict (1 : ℝ) fun x ↦ by
    simp only [mem_Icc, sub_nonneg, sub_le_self_iff, and_comm]

/-- **The uniform cube.** For a monotone square-integrable function on the cube `[0, 1]^ι`, the
reflection `x ↦ 1 - x` gives a nonpositive covariance and an antithetic pair of variance at most
`Var(f) / 2`. -/
example {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : Monotone f)
    (hf2 : MemLp f 2 (Measure.pi fun _ ↦ uniform)) :
    cov[f, fun x ↦ f fun i ↦ 1 - x i; Measure.pi fun _ ↦ uniform] ≤ 0 ∧
      Var[fun x ↦ (f x + f fun i ↦ 1 - x i) / 2; Measure.pi fun _ ↦ uniform] ≤
        Var[f; Measure.pi fun _ ↦ uniform] / 2 :=
  variance_antithetic_le _ (T := fun _ x ↦ 1 - x) (fun _ _ _ h ↦ sub_le_sub_left h 1)
    (fun _ ↦ measurePreserving_one_sub) hf hf2

/-- Integrals against the uniform law. -/
theorem integral_uniform (f : ℝ → ℝ) : ∫ x, f x ∂uniform = ∫ x in (0 : ℝ)..1, f x := by
  rw [uniform, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- A continuous function is square integrable for the uniform law. -/
theorem memLp_uniform {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 uniform :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (hf.pow 2).continuousOn.integrableOn_Icc

/-! ### The identity -/

theorem variance_id_uniform : Var[fun x ↦ x; uniform] = 1 / 12 := by
  rw [variance_eq_sub (memLp_uniform continuous_id')]
  simp only [Pi.pow_apply, integral_uniform, integral_id, integral_pow]
  norm_num

/-- `Cov(f, f ∘ S) = -1/12` for `f x = x`. -/
example : cov[fun x ↦ x, fun x ↦ 1 - x; uniform] = -1 / 12 := by
  rw [covariance_const_sub_right ((memLp_uniform continuous_id').integrable one_le_two),
    covariance_self aemeasurable_id', variance_id_uniform]
  norm_num

/-- The antithetic pair of `f x = x` is the constant `1/2`. -/
example : Var[fun x ↦ (x + (1 - x)) / 2; uniform] = 0 := by
  rw [show (fun x : ℝ ↦ (x + (1 - x)) / 2) = fun _ ↦ 1 / 2 by ext; ring]
  simp [variance_eq_integral aemeasurable_const]

/-! ### The exponential -/

theorem variance_exp_uniform :
    Var[Real.exp; uniform] = (Real.exp 1 ^ 2 - 1) / 2 - (Real.exp 1 - 1) ^ 2 := by
  have h : ∫ x in (0 : ℝ)..1, Real.exp x ^ 2 = (Real.exp 1 ^ 2 - 1) / 2 := by
    simp_rw [← Real.exp_natCast_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (by norm_num), integral_exp]
    simp
    ring
  rw [variance_eq_sub (memLp_uniform Real.continuous_exp)]
  simp only [Pi.pow_apply, integral_uniform, h, integral_exp, Real.exp_zero]

theorem covariance_exp_uniform :
    cov[Real.exp, fun x ↦ Real.exp (1 - x); uniform] = Real.exp 1 - (Real.exp 1 - 1) ^ 2 := by
  have h (x : ℝ) : Real.exp x * Real.exp (1 - x) = Real.exp 1 := by
    rw [← Real.exp_add, add_sub_cancel]
  have h' : ∫ x in (0 : ℝ)..1, Real.exp (1 - x) = Real.exp 1 - 1 := by
    rw [intervalIntegral.integral_comp_sub_left Real.exp 1, integral_exp]
    simp
  rw [covariance_eq_sub (memLp_uniform Real.continuous_exp) (memLp_uniform (by fun_prop))]
  simp only [Pi.mul_apply, h, integral_uniform, h', integral_exp, Real.exp_zero]
  simp
  ring

/-- The variance of the antithetic pair of the exponential function. -/
example : Var[fun x ↦ (Real.exp x + Real.exp (1 - x)) / 2; uniform] =
    ((Real.exp 1 ^ 2 - 1) + 2 * Real.exp 1) / 4 - (Real.exp 1 - 1) ^ 2 := by
  rw [variance_add_comp_div_two measurePreserving_one_sub (memLp_uniform Real.continuous_exp),
    variance_exp_uniform, covariance_exp_uniform]
  ring

/-! ### A function that is not monotone -/

/-- For `f x = (x - 1/2) ^ 2` the antithetic pair has variance `Var(f) = 1/180`: without
monotonicity the bound `Var(f) / 2` fails. -/
example : Var[fun x ↦ ((x - 1 / 2) ^ 2 + ((1 - x) - 1 / 2) ^ 2) / 2; uniform] = 1 / 180 ∧
    Var[fun x ↦ (x - 1 / 2) ^ 2; uniform] = 1 / 180 := by
  have h : Var[fun x ↦ (x - 1 / 2) ^ 2; uniform] = 1 / 180 := by
    rw [variance_eq_sub (memLp_uniform (by fun_prop))]
    simp only [Pi.pow_apply, integral_uniform, ← pow_mul]
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2),
      intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * 2)), integral_pow, integral_pow]
    norm_num
  refine ⟨?_, h⟩
  rw [← h]
  congr 1
  ext x
  ring

end TauCeti.Examples.Antithetic
