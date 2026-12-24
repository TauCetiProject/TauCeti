/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic

import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.OrnsteinUhlenbeck.RelativeEntropy

/-!
# Relative entropy along the Ornstein–Uhlenbeck semigroup: examples

The bound `klDiv (μ.bind (ouKernel t)) γ ≤ e^(-2t) klDiv μ γ` of
`TauCeti.Probability.klDiv_bind_ouKernel_le`, for a probability law `μ` and `t ≥ 0`, is checked on
Gaussian laws.

* For a translate of the standard Gaussian law `γ` it is an equality.
* For twice the Gaussian law, which is not a probability law, it fails at every `t > 0`.
* For `μ = γ` it fails at every `t < 0`, in every positive dimension.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The Ornstein–Uhlenbeck kernels keep isotropic Gaussian laws Gaussian: the mean is multiplied by
`e^(-t)`, and the variance `v` moves to `e^(-2t) v + (1 - e^(-2t))`. -/
theorem multivariateGaussian_bind_ouKernel [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t)
    (m : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) :
    (multivariateGaussian m (v • 1)).bind (ouKernel t) =
      multivariateGaussian (Real.exp (-t) • m)
        ((Real.exp (-2 * t) * v + (1 - Real.exp (-2 * t))) • 1) := by
  have h1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have h := congrArg (fun κ ↦ κ m) (gaussianKernel_comp (ι := ι) (c := 1) (v := v)
    (c' := √(Real.exp (-2 * t))) hv (sub_nonneg.2 h1))
  simp only [Kernel.comp_apply, gaussianKernel_apply, one_smul, mul_one,
    Real.sqrt_exp_neg_two_mul, he] at h
  rw [ouKernel_eq_noiseKernel, noiseKernel_eq_gaussianKernel, Real.sqrt_exp_neg_two_mul]
  exact h

/-- **The decay rate is attained**: for a translate of the standard Gaussian law the relative
entropy at time `t ≥ 0` is exactly `e^(-2t)` times the initial one. -/
example [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t) (m : EuclideanSpace ℝ ι) :
    klDiv ((multivariateGaussian m 1).bind (ouKernel t)) (stdGaussian (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (Real.exp (-2 * t)) *
        klDiv (multivariateGaussian m 1) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hK (a : EuclideanSpace ℝ ι) : klDiv (multivariateGaussian a 1)
      (stdGaussian (EuclideanSpace ℝ ι)) = ENNReal.ofReal (‖a‖ ^ 2 / 2) := by
    simpa [multivariateGaussian_zero_one] using
      klDiv_multivariateGaussian_smul_one a 0 zero_lt_one zero_lt_one
  have h := multivariateGaussian_bind_ouKernel ht m zero_le_one
  rw [mul_one, add_sub_cancel, one_smul] at h
  rw [h, hK, hK, ← ENNReal.ofReal_mul (Real.exp_pos _).le, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring_nf

/-- **The law must be a probability law.** Twice the standard Gaussian law is invariant and has
finite positive relative entropy, so its relative entropy does not decay. -/
example {t : ℝ} (ht : 0 < t) :
    ¬klDiv (((2 : ℝ≥0) • stdGaussian (EuclideanSpace ℝ ι)).bind (ouKernel t))
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (-2 * t)) *
        klDiv ((2 : ℝ≥0) • stdGaussian (EuclideanSpace ℝ ι))
          (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hinv : ((2 : ℝ≥0) • stdGaussian (EuclideanSpace ℝ ι)).bind (ouKernel t) =
      (2 : ℝ≥0) • stdGaussian (EuclideanSpace ℝ ι) := by
    rw [Measure.bind_smul _ _ (ouKernel t).measurable.aemeasurable, (invariant_ouKernel ht.le).def]
  rw [hinv, not_le]
  have hD0 : klDiv ((2 : ℝ≥0) • stdGaussian (EuclideanSpace ℝ ι))
      (stdGaussian (EuclideanSpace ℝ ι)) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ μ Set.univ) (klDiv_eq_zero_iff.1 h)
    simp at h1
  have hDt : klDiv ((2 : ℝ≥0) • stdGaussian (EuclideanSpace ℝ ι))
      (stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞ := klDiv_ne_top_of_le_smul le_rfl
  have hr : ENNReal.ofReal (Real.exp (-2 * t)) < 1 :=
    ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (by linarith))
  simpa using ENNReal.mul_lt_mul_left hD0 hDt hr

/-- **The time must be nonnegative.** At a negative time the kernel dilates, so the law of a
standard Gaussian input is no longer standard and its relative entropy is positive, although the
initial relative entropy vanishes. -/
example [Nonempty ι] {t : ℝ} (ht : t < 0) :
    ¬klDiv ((stdGaussian (EuclideanSpace ℝ ι)).bind (ouKernel t))
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (-2 * t)) *
        klDiv (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  have h1 : 1 < Real.exp (-2 * t) := Real.one_lt_exp_iff.2 (by linarith)
  have hlaw : (stdGaussian (EuclideanSpace ℝ ι)).bind (ouKernel t) =
      multivariateGaussian 0 (Real.exp (-2 * t) • 1) := by
    have hd : (ouKernel (ι := ι) t : EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) =
        fun x ↦ Measure.dirac (Real.exp (-t) • x) := funext (ouKernel_apply_of_nonpos ht.le)
    rw [hd, Measure.bind_dirac_eq_map _ (by fun_prop),
      show Real.exp (-2 * t) = Real.exp (-t) ^ 2 by rw [← Real.exp_natCast_mul]; push_cast; ring_nf,
      EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian]
    simp
  rw [hlaw, klDiv_self, mul_zero, nonpos_iff_eq_zero, ← multivariateGaussian_zero_one]
  have h2 := klDiv_multivariateGaussian_smul_one (0 : EuclideanSpace ℝ ι) 0
    (Real.exp_pos (-2 * t)) zero_lt_one
  rw [one_smul] at h2
  rw [h2, ENNReal.ofReal_eq_zero, not_le]
  have h3 := Real.log_lt_sub_one_of_pos (Real.exp_pos (-2 * t)) h1.ne'
  simp only [div_one, sub_self, norm_zero]
  have : 0 < Real.exp (-2 * t) - 1 - Real.log (Real.exp (-2 * t)) := by linarith
  positivity

end TauCeti.Probability
