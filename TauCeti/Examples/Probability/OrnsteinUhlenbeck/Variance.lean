/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.OrnsteinUhlenbeck.Variance

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Bivariate.Sign
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.HasLaw
import TauCeti.Probability.OrnsteinUhlenbeck.Mehler
import TauCeti.Probability.OrnsteinUhlenbeck.TwoTimeLaw

/-!
# Variance along the Ornstein–Uhlenbeck semigroup: examples

Let `γ` be the standard Gaussian law and `P_t` the Ornstein–Uhlenbeck semigroup. The bound
`Var_γ(P_t f) ≤ e^(-2t) Var_γ(f)` of `TauCeti.Probability.variance_ouSemigroup_le`, for `t ≥ 0` and
`f` square integrable, is checked on functions of one coordinate.

* For the sign of a coordinate the variance at time `t` is `(2 / π) arcsin (e^(-2t))`, and for the
  indicator of a half-space it is a quarter of that.
* For the square of a coordinate the variance at every real time `t` is `2 e^(-4t)`, so the bound
  fails at every `t < 0`.
* For `exp ((x i)² / 4)`, which is not square integrable, the variance is Mathlib's junk value `0`,
  while the variance at every time `t > 0` is positive.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- A coordinate of a standard Gaussian vector is a standard Gaussian variable. -/
private theorem measurePreserving_eval_stdGaussian (i : ι) :
    MeasurePreserving (fun x : EuclideanSpace ℝ ι ↦ x i) (stdGaussian (EuclideanSpace ℝ ι))
      (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) i).comp measurePreserving_ofLp_stdGaussian

private theorem memLp_sign_eval (i : ι) (p : ENNReal) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ Real.sign (x i)) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine .of_bound (measurable_real_sign.comp (by fun_prop)).aestronglyMeasurable 1
    (.of_forall fun x ↦ ?_)
  rcases Real.sign_apply_eq (x i) with h | h | h <;> simp [h]

/-- The correlation of the sign of a coordinate at times `0` and `t ≥ 0` is
`(2 / π) arcsin (e^(-t))`. -/
private theorem integral_sign_mul_ouSemigroup_sign {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    ∫ x, Real.sign (x i) * ouSemigroup t (fun y ↦ Real.sign (y i)) x
      ∂stdGaussian (EuclideanSpace ℝ ι) = 2 / π * arcsin (exp (-t)) := by
  classical
  have hm : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.sign (p.1 i) * Real.sign (p.2 i) :=
    (measurable_real_sign.comp (by fun_prop)).mul (measurable_real_sign.comp (by fun_prop))
  have hint : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.sign (p.1 i) * Real.sign (p.2 i))
      (stdGaussian (EuclideanSpace ℝ ι) ⊗ₘ ouKernel t) := by
    refine .of_bound hm.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    rcases Real.sign_apply_eq (p.1 i) with h | h | h <;>
      rcases Real.sign_apply_eq (p.2 i) with h' | h' | h' <;> simp [h, h']
  have hS := posSemidef_fromBlocks_one_exp_neg_smul_one (ι := ι) ht
  simp_rw [ouSemigroup_def, ← integral_const_mul]
  rw [← Measure.integral_compProd hint, stdGaussian_compProd_ouKernel ht,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp only [EuclideanSpace.sumEquivProd_apply_fst, EuclideanSpace.sumEquivProd_apply_snd]
  rw [integral_sign_mul_sign_multivariateGaussian hS (Sum.inl i) (Sum.inr i)]
  simp

/-- **The sign of a coordinate**: its variance at time `t` is `(2 / π) arcsin (e^(-2t))`, which
decreases from `1` at time `0`. For `t ≤ 0` the semigroup fixes the sign, and both sides are `1`. -/
theorem variance_ouSemigroup_sign_eval (t : ℝ) (i : ι) :
    variance (ouSemigroup t fun x ↦ Real.sign (x i)) (stdGaussian (EuclideanSpace ℝ ι)) =
      2 / π * arcsin (exp (-2 * t)) := by
  wlog ht : 0 ≤ t generalizing t
  · have h0 := this 0 le_rfl
    have hP : ouSemigroup t (fun x : EuclideanSpace ℝ ι ↦ Real.sign (x i)) =
        fun x ↦ Real.sign (x i) := by
      ext x
      simp [ouSemigroup_of_nonpos (le_of_not_ge ht), Real.sign_mul_of_pos (exp_pos (-t))]
    rw [ouSemigroup_zero, mul_zero, exp_zero, arcsin_one] at h0
    rw [hP, h0, arcsin_of_one_le (one_le_exp (by linarith))]
  have hf := memLp_sign_eval i 2
  have hmean : ∫ x, Real.sign (x i) ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
    have h := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι)).integral_comp_stdGaussian
      fun x ↦ Real.sign (x i)
    simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, Real.sign_neg, integral_neg] at h
    linarith
  rw [variance_eq_sub (memLp_ouSemigroup ht one_le_two hf),
    integral_ouSemigroup ht (hf.integrable one_le_two), hmean]
  simp only [Pi.pow_apply, sq]
  rw [integral_ouSemigroup_mul_ouSemigroup ht ht hf hf,
    integral_sign_mul_ouSemigroup_sign (add_nonneg ht ht), mul_zero, sub_zero]
  ring_nf

/-- **A half-space**: the variance of its indicator at time `t` is
`arcsin (e^(-2t)) / (2 π)`, which decreases from `1 / 4` at time `0`. For `t ≤ 0` the semigroup
fixes the indicator, and both sides are `1 / 4`. -/
theorem variance_ouSemigroup_indicator_halfSpace (t : ℝ) (i : ι) :
    variance (ouSemigroup t ({x | 0 < x i}.indicator 1)) (stdGaussian (EuclideanSpace ℝ ι)) =
      arcsin (exp (-2 * t)) / (2 * π) := by
  classical
  wlog ht : 0 ≤ t generalizing t
  · have h0 := this 0 le_rfl
    have hP : ouSemigroup t ({x : EuclideanSpace ℝ ι | 0 < x i}.indicator 1) =
        {x | 0 < x i}.indicator 1 := by
      ext x
      simp [ouSemigroup_of_nonpos (le_of_not_ge ht), Set.indicator_apply, exp_pos]
    rw [ouSemigroup_zero, mul_zero, exp_zero, arcsin_one] at h0
    rw [hP, h0, arcsin_of_one_le (one_le_exp (by linarith))]
  have hne : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι), x i ≠ 0 := by
    simpa [multivariateGaussian_zero_one] using ae_eval_ne_multivariateGaussian
      (Matrix.PosSemidef.one (n := ι)) 0 (i := i) (by simp) 0
  -- Off a hyperplane, the indicator is an affine function of the sign.
  have hP : ouSemigroup t ({x : EuclideanSpace ℝ ι | 0 < x i}.indicator 1)
      =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
        fun x ↦ 1 / 2 + 1 / 2 * ouSemigroup t (fun y ↦ Real.sign (y i)) x := by
    rw [← (invariant_ouKernel ht).def] at hne
    filter_upwards [Measure.ae_ae_of_ae_comp hne] with x hx
    have hint : Integrable (fun y ↦ Real.sign (y i)) (ouKernel t x) := by
      refine .of_bound (measurable_real_sign.comp (by fun_prop)).aestronglyMeasurable 1
        (.of_forall fun y ↦ ?_)
      rcases Real.sign_apply_eq (y i) with h | h | h <;> simp [h]
    calc ouSemigroup t ({x : EuclideanSpace ℝ ι | 0 < x i}.indicator 1) x
        = ∫ y, (1 / 2 + 1 / 2 * Real.sign (y i)) ∂ouKernel t x := by
          rw [ouSemigroup_def]
          refine integral_congr_ae ?_
          filter_upwards [hx] with y hy
          rcases hy.lt_or_gt with h | h
          · simp [h.not_gt, Real.sign_of_neg h]
          · norm_num [h, Real.sign_of_pos h]
      _ = _ := by
          rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul,
            ouSemigroup_def]
          simp
  have hm := (memLp_ouSemigroup ht one_le_two (memLp_sign_eval i 2)).aestronglyMeasurable
  rw [variance_congr hP, variance_const_add (hm.const_mul _), variance_const_mul,
    variance_ouSemigroup_sign_eval]
  ring

/-- **The square of a coordinate**: its variance at every real time `t` is `2 e^(-4t)`. For `t ≥ 0`
this is `e^(-4t)` times the initial variance, smaller than the general bound `e^(-2t)`. -/
theorem variance_ouSemigroup_eval_sq (t : ℝ) (i : ι) :
    variance (ouSemigroup t fun x ↦ x i ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) =
      2 * exp (-4 * t) := by
  have hP : ouSemigroup t (fun x : EuclideanSpace ℝ ι ↦ x i ^ 2) =
      fun x ↦ max (1 - exp (-2 * t)) 0 + exp (-2 * t) * x i ^ 2 := by
    classical
    ext x
    rcases le_total 0 t with ht | ht
    · have h := ouSemigroup_inner_sq ht (EuclideanSpace.single i 1) x
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.norm_single,
        norm_one, one_pow, mul_one] at h
      rw [h, max_eq_left (sub_nonneg.2 (exp_le_one_iff.2 (by linarith))), add_comm]
    · rw [ouSemigroup_of_nonpos ht,
        max_eq_right (sub_nonpos.2 (one_le_exp (by linarith))), zero_add]
      simp [mul_pow, Real.exp_neg_sq]
  have hv : variance (fun x ↦ x i ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) =
      variance (fun y ↦ y ^ 2) (gaussianReal 0 1) :=
    (measurePreserving_eval_stdGaussian i).variance_fun_comp (f := fun y ↦ y ^ 2) (by fun_prop)
  rw [hP, variance_const_add (by fun_prop), variance_const_mul, hv,
    variance_sq_gaussianReal_zero_one, ← exp_natCast_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- **The time must be nonnegative.** At a negative time the semigroup dilates, and the variance of
the square of a coordinate grows faster than `e^(-2t)`. -/
example {t : ℝ} (ht : t < 0) (i : ι) :
    exp (-2 * t) * variance (fun x ↦ x i ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) <
      variance (ouSemigroup t fun x ↦ x i ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have h0 := variance_ouSemigroup_eval_sq 0 i
  rw [ouSemigroup_zero, mul_zero, exp_zero, mul_one] at h0
  rw [h0, variance_ouSemigroup_eval_sq, mul_comm]
  gcongr 2 * ?_
  exact exp_lt_exp.2 (by linarith)

/-- At a time `t > 0` the semigroup maps `exp ((x i)² / 4)` to a multiple of `exp (b (x i)²)` with
`0 < b < 1 / 4`. -/
private theorem exists_ouSemigroup_exp_sq_div_four_eq {t : ℝ} (ht : 0 < t) (i : ι) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < 1 / 4 ∧
      ouSemigroup t (fun x : EuclideanSpace ℝ ι ↦ exp (x i ^ 2 / 4)) =
        fun x ↦ a * exp (b * x i ^ 2) := by
  set r := exp (-2 * t) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.2 (by linarith)
  refine ⟨(1 - 2 * (1 / 4) * (1 - r)) ^ (-1 / 2 : ℝ), r / (2 * (1 + r)),
    rpow_pos_of_pos (by linarith) _, by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  ext x
  have h := (hasLaw_eval_ouKernel t x i).integral_exp_mul_sq_gaussianReal_noncentral (1 / 4)
  rw [coe_toNNReal _ (by linarith)] at h
  simp_rw [ouSemigroup_def, div_eq_inv_mul (_ ^ 2) (4 : ℝ), ← one_div, h, ← hr]
  congr 2
  have hden : 1 - 2 * (1 / 4) * (1 - r) = (1 + r) / 2 := by ring
  rw [mul_pow, Real.exp_neg_sq, ← hr, hden]
  field_simp
  ring

/-- **The function must be square integrable.** The function `exp ((x i)² / 4)` is not, so that its
variance is the junk value `0`. Its image under the semigroup at any time `t > 0` is square
integrable and has positive variance. -/
example {t : ℝ} (ht : 0 < t) (i : ι) :
    variance (fun x ↦ exp (x i ^ 2 / 4)) (stdGaussian (EuclideanSpace ℝ ι)) = 0 ∧
      MemLp (ouSemigroup t fun x ↦ exp (x i ^ 2 / 4)) 2 (stdGaussian (EuclideanSpace ℝ ι)) ∧
      0 < variance (ouSemigroup t fun x ↦ exp (x i ^ 2 / 4))
        (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  have hγ := (measurePreserving_eval_stdGaussian i).hasLaw
  obtain ⟨a, b, ha0, hb0, hb1, hP⟩ := exists_ouSemigroup_exp_sq_div_four_eq ht i
  have hsq (c : ℝ) : (fun x : EuclideanSpace ℝ ι ↦ exp (c * x i ^ 2) ^ 2) =
      fun x ↦ exp (2 * c * x i ^ 2) := by
    ext x
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  have hmem : MemLp (fun x : EuclideanSpace ℝ ι ↦ exp (b * x i ^ 2)) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop), hsq,
      hγ.integrable_exp_mul_sq_gaussianReal_iff]
    norm_num
    linarith
  rw [hP]
  refine ⟨variance_of_not_memLp (by fun_prop) fun h ↦ ?_, hmem.const_mul a, ?_⟩
  · have h1 := (memLp_two_iff_integrable_sq (by fun_prop)).1 h
    simp_rw [div_eq_inv_mul (_ ^ 2) (4 : ℝ)] at h1
    rw [hsq, hγ.integrable_exp_mul_sq_gaussianReal_iff] at h1
    norm_num at h1
  · refine (variance_nonneg _ _).lt_of_ne' fun h ↦ ?_
    -- A continuous function with variance zero is constant.
    have hconst := (Continuous.ae_eq_iff_eq (stdGaussian (EuclideanSpace ℝ ι)) (by fun_prop)
      continuous_const).1 (ae_eq_integral_of_variance_eq_zero (hmem.const_mul a) h)
    have h01 := (congrFun hconst 0).trans (congrFun hconst (EuclideanSpace.single i 1)).symm
    simp [ha0.ne', hb0.ne'] at h01

end TauCeti.Probability
