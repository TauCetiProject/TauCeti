/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Basic
import TauCeti.Probability.Concentration.Poincare.Transport

/-!
# Sharpness of the Gaussian logarithmic Sobolev constant

For the standard Gaussian and `f x = exp (a * x / 2)`, this file computes both the entropy
of `f²` and twice its gradient energy. Both are `(a² / 2) exp (a² / 2)`. Consequently no
logarithmic Sobolev inequality can hold for the standard Gaussian with constant less than `1`.
This is the sharpness check, not a proof of the Gaussian logarithmic Sobolev inequality.
Together with that inequality (`TauCeti.Probability.logSobolevInequality_gaussianReal`), and
after rescaling to the standard Gaussian, it shows that the Gaussian with mean `m` and variance
`v` has log-Sobolev constant `C` exactly when `v ≤ C`
(`TauCeti.Probability.logSobolevInequality_gaussianReal_iff`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ContDiff

namespace TauCeti.Probability

/-- The entropy of the squared exponential test under the standard Gaussian. -/
theorem entropy_exp_half_sq_gaussianReal (a : ℝ) :
    (gaussianReal 0 1).entropy (fun x => exp (a * x / 2) ^ 2) =
      (a ^ 2 / 2) * exp (a ^ 2 / 2) := by
  simp_rw [pow_two, Real.exp_half_mul_exp_half]
  rw [Measure.entropy_def, integral_exp_mul_gaussianReal, Real.log_exp]
  have hint : (∫ x : ℝ, exp (a * x) * log (exp (a * x)) ∂gaussianReal 0 1) =
      a * ∫ x : ℝ, x * exp (a * x) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.log_exp]
    ring
  rw [hint, integral_mul_exp_mul_gaussianReal, NNReal.coe_one]
  ring_nf

/-- The gradient energy of the exponential test under the standard Gaussian. -/
theorem integral_sq_norm_fderiv_exp_half_gaussianReal (a : ℝ) :
    (∫ x : ℝ, ‖fderiv ℝ (fun y : ℝ => exp (a * y / 2)) x‖ ^ 2 ∂gaussianReal 0 1) =
      (a ^ 2 / 4) * exp (a ^ 2 / 2) := by
  have heq : (fun x : ℝ => ‖fderiv ℝ (fun y : ℝ => exp (a * y / 2)) x‖ ^ 2) =
      fun x => (a ^ 2 / 4) * exp (a * x) := by
    funext x
    have hfun : (fun y : ℝ => exp (a * y / 2)) = fun y => exp ((a / 2) * y) := by
      funext y
      congr 1
      ring
    rw [hfun, norm_fderiv_exp_mul]
    have hx : (a / 2) * x = a * x / 2 := by ring
    rw [hx, mul_pow, sq_abs, pow_two (exp (a * x / 2)),
      Real.exp_half_mul_exp_half]
    ring
  rw [heq, integral_const_mul, integral_exp_mul_gaussianReal]
  norm_num

/-- The exponential test attains equality in the logarithmic Sobolev bound at constant `1`. -/
theorem entropy_exp_half_sq_eq_two_energy_gaussianReal (a : ℝ) :
    (gaussianReal 0 1).entropy (fun x => exp (a * x / 2) ^ 2) =
      2 * ∫ x : ℝ, ‖fderiv ℝ (fun y : ℝ => exp (a * y / 2)) x‖ ^ 2 ∂gaussianReal 0 1 := by
  rw [entropy_exp_half_sq_gaussianReal, integral_sq_norm_fderiv_exp_half_gaussianReal]
  ring

/-- Any logarithmic Sobolev constant for the standard Gaussian is at least `1`. -/
theorem one_le_of_logSobolevInequality_gaussianReal {C : ℝ}
    (hC : (gaussianReal 0 1).LogSobolevInequality C) : 1 ≤ C := by
  let f : ℝ → ℝ := fun x => exp (1 * x / 2)
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hsg : HasSubgaussianMGF (fun x : ℝ => x) 1 (gaussianReal 0 1) := by
    refine ⟨integrable_exp_mul_gaussianReal, ?_⟩
    intro t
    simp [mgf_fun_id_gaussianReal]
  have hdf : MemLp (fun x => ‖fderiv ℝ f x‖) 2 (gaussianReal 0 1) := by
    have h : MemLp (fun x : ℝ => |(1 : ℝ) / 2| * exp ((1 / 2) * x)) 2
        (gaussianReal 0 1) := by
      simpa using (hsg.memLp_exp_mul (1 / 2) 2).const_mul |(1 : ℝ) / 2|
    convert h using 1
    funext x
    dsimp [f]
    have hfun : (fun y : ℝ => exp (1 * y / 2)) = fun y => exp ((1 / 2) * y) := by
      funext y
      congr 1
      ring
    rw [hfun, norm_fderiv_exp_mul]
  have hf2 : Integrable (fun x => f x ^ 2) (gaussianReal 0 1) := by
    simp_rw [f, pow_two, Real.exp_half_mul_exp_half]
    exact integrable_exp_mul_gaussianReal 1
  have hf2log : Integrable (fun x => f x ^ 2 * log (f x ^ 2)) (gaussianReal 0 1) := by
    have h := integrable_mul_exp_mul_gaussianReal 0 1 1
    convert h using 1
    funext x
    simp only [f, one_mul]
    rw [pow_two (exp (x / 2)), Real.exp_half_mul_exp_half, log_exp]
    ring
  have h := hC.apply f hf hdf hf2 hf2log
  dsimp [f] at h
  rw [entropy_exp_half_sq_gaussianReal, integral_sq_norm_fderiv_exp_half_gaussianReal] at h
  have hexp : 0 < exp ((1 : ℝ) ^ 2 / 2) := exp_pos _
  nlinarith

/-- No constant smaller than `1` satisfies the standard Gaussian logarithmic Sobolev inequality. -/
theorem not_logSobolevInequality_gaussianReal {C : ℝ} (hC : C < 1) :
    ¬ (gaussianReal 0 1).LogSobolevInequality C := by
  intro h
  exact (not_le_of_gt hC) (one_le_of_logSobolevInequality_gaussianReal h)

/-- The Gaussian on `ℝ` with mean `m` and variance `v` has logarithmic Sobolev constant `C`
exactly when `v ≤ C`. For `v = 0` it is the Dirac mass at `m`, whose admissible constants are
the nonnegative ones: the test function `x ↦ x - m` has zero entropy and unit energy. -/
theorem logSobolevInequality_gaussianReal_iff (m : ℝ) (v : ℝ≥0) {C : ℝ} :
    (gaussianReal m v).LogSobolevInequality C ↔ (v : ℝ) ≤ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ (logSobolevInequality_gaussianReal m v).mono h⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var] at h
    have hd (x : ℝ) : ‖fderiv ℝ (fun y : ℝ ↦ y - m) x‖ = 1 := by
      rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.norm_id]
    have hdirac := h.apply (fun x ↦ x - m) (by fun_prop)
      (by simp only [hd]; exact memLp_const 1) (integrable_dirac (by simp))
      (integrable_dirac (by simp))
    simp only [hd, Measure.entropy_def, integral_dirac, sub_self] at hdirac
    norm_num at hdirac
    rw [NNReal.coe_zero]
    linarith
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hstd := (h.map_add_right (-m)).map_smul (a := (√(v : ℝ))⁻¹)
  have hmap : ((gaussianReal m v).map (· + -m)).map (fun x ↦ (√(v : ℝ))⁻¹ • x) =
      gaussianReal 0 1 := by
    simp only [smul_eq_mul, gaussianReal_map_add_const, gaussianReal_map_const_mul,
      add_neg_cancel, mul_zero]
    congr 1
    refine NNReal.eq ?_
    rw [NNReal.coe_mul, NNReal.coe_mk, inv_pow, Real.sq_sqrt hv'.le, inv_mul_cancel₀ hv'.ne',
      NNReal.coe_one]
  rw [hmap, inv_pow, Real.sq_sqrt hv'.le] at hstd
  have hle := mul_le_mul_of_nonneg_left (one_le_of_logSobolevInequality_gaussianReal hstd) hv'.le
  rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hv'.ne', one_mul] at hle

end TauCeti.Probability
