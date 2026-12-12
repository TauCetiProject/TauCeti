/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Affine
import TauCeti.Probability.Moments.Basic

/-!
# Exponential antithetic pairs on the uniform interval

For a uniform draw `X` on the unit interval, the reflected draw `1-X` has the same law.
The product of `exp(t X)` and `exp(t (1-X))` is the constant `exp t`. This gives the
exact covariance and variance of the antithetic average, including the case `t = 0`.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability

namespace ProbabilityTheory.HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The covariance of the reflected exponentials and the variances before and after averaging,
in terms of the moment-generating function of the unit uniform law. -/
theorem uniform_antithetic_exp_moments (hX : HasLaw X (uniformMeasure 0 1) P) (t : ℝ) :
    covariance (fun ω ↦ exp (t * X ω)) (fun ω ↦ exp (t * (1 - X ω))) P =
        exp t - mgf id (uniformMeasure 0 1) t ^ 2 ∧
      variance (fun ω ↦ exp (t * X ω)) P =
        mgf id (uniformMeasure 0 1) (2 * t) - mgf id (uniformMeasure 0 1) t ^ 2 ∧
      variance (fun ω ↦ (2 : ℝ)⁻¹ * (exp (t * X ω) + exp (t * (1 - X ω)))) P =
        (mgf id (uniformMeasure 0 1) (2 * t) + exp t) / 2 -
          mgf id (uniformMeasure 0 1) t ^ 2 := by
  have := hX.isProbabilityMeasure
  let Y := fun ω ↦ 1 - X ω
  have hY : HasLaw Y (uniformMeasure 0 1) P := by
    simpa [Y, sub_eq_add_neg] using hX.affine_neg_uniformMeasure 1 (by norm_num : (-1 : ℝ) < 0)
  have moments (Z : Ω → ℝ) (hZ : HasLaw Z (uniformMeasure 0 1) P) :
      MemLp (fun ω ↦ exp (t * Z ω)) 2 P ∧
      (∫ ω, exp (t * Z ω) ∂P) = mgf id (uniformMeasure 0 1) t ∧
      variance (fun ω ↦ exp (t * Z ω)) P =
        mgf id (uniformMeasure 0 1) (2 * t) - mgf id (uniformMeasure 0 1) t ^ 2 := by
    have hex (s : ℝ) : (∫ ω, exp (s * Z ω) ∂P) = mgf id (uniformMeasure 0 1) s := by
      simpa only [mgf, id_eq, Function.comp_apply] using hZ.integral_comp
        (integrable_exp_mul_id_uniformMeasure (a := 0) (b := 1) (t := s)).aestronglyMeasurable
    have hpow (z : ℝ) : exp (t * z) ^ 2 = exp ((2 * t) * z) := by
      rw [sq, ← exp_add]
      congr 1
      ring
    have he : Integrable (fun ω ↦ exp (2 * (t * Z ω))) P := by
      simpa only [Function.comp_def, mul_assoc] using hZ.integrable_comp
        (integrable_exp_mul_id_uniformMeasure (a := 0) (b := 1) (t := 2 * t))
    have hm : MemLp (fun ω ↦ exp (t * Z ω)) 2 P := by
      simpa using (TauCeti.memLp_exp_iff_integrable_exp_mul (Z := fun ω ↦ t * Z ω) two_pos).2 he
    refine ⟨hm, hex t, ?_⟩
    rw [variance_eq_sub hm]
    simp only [Pi.pow_apply, hpow, hex]
  obtain ⟨hx, hx₁, hx₂⟩ := moments X hX
  obtain ⟨hy, hy₁, hy₂⟩ := moments Y hY
  have product : (fun ω ↦ exp (t * X ω)) * (fun ω ↦ exp (t * Y ω)) = fun _ ↦ exp t := by
    funext ω
    rw [Pi.mul_apply, ← exp_add]
    congr 1
    dsimp [Y]
    ring
  have hc : covariance (fun ω ↦ exp (t * X ω)) (fun ω ↦ exp (t * Y ω)) P =
      exp t - mgf id (uniformMeasure 0 1) t ^ 2 := by
    rw [covariance_eq_sub hx hy, product, integral_const, probReal_univ, one_smul, hx₁, hy₁, sq]
  refine ⟨hc, hx₂, ?_⟩
  rw [variance_const_mul, variance_fun_add hx hy, hx₂, hy₂, hc]
  ring

/-- For `exp X`, the plain variance is about `0.24204` and the variance of the average of
the reflected pair is about `0.00391`. -/
theorem uniform_antithetic_exp_variance (hX : HasLaw X (uniformMeasure 0 1) P) :
    variance (fun ω ↦ exp (X ω)) P = (exp 1 ^ 2 - 1) / 2 - (exp 1 - 1) ^ 2 ∧
    variance (fun ω ↦ (2 : ℝ)⁻¹ * (exp (X ω) + exp (1 - X ω))) P =
      ((exp 1 ^ 2 - 1) + 2 * exp 1) / 4 - (exp 1 - 1) ^ 2 := by
  have h₁ : mgf id (uniformMeasure 0 1) 1 = exp 1 - 1 := by
    rw [mgf_id_uniformMeasure (by norm_num) (by norm_num)]
    norm_num
  have he : exp 2 = exp 1 ^ 2 := by rw [sq, ← exp_add]; norm_num
  have h₂ : mgf id (uniformMeasure 0 1) 2 = (exp 1 ^ 2 - 1) / 2 := by
    rw [mgf_id_uniformMeasure (by norm_num) (by norm_num)]
    norm_num only [mul_one, mul_zero, exp_zero, sub_zero, one_mul, he]
  have h := (hX.uniform_antithetic_exp_moments 1).2
  simp only [one_mul, mul_one, h₁, h₂] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ring

end ProbabilityTheory.HasLaw
