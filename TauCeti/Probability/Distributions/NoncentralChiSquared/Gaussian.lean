/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms
public import TauCeti.Probability.Moments.Determinacy
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Gaussian constructions of noncentral chi-squared laws

A sum of squares of independent unit-variance real Gaussians has noncentral chi-squared law.
Its degree is the number of coordinates and its noncentrality is the sum of squared means.
Equivalently, the squared norm of a Gaussian vector with identity covariance has noncentrality
equal to the squared norm of its mean. The empty coordinate type gives the point mass at zero.
In one dimension, the square of a unit-variance Gaussian with mean `m` has degree one and
noncentrality `m ^ 2`. This gives the exponential moments `𝔼 exp (t * Y ^ 2)` of the square of a
real Gaussian variable `Y` of arbitrary mean and variance.

The identification uses the Gaussian-square moment-generating function and
`TauCeti.Measure.ext_of_mgf`. The product-law equality also yields the construction for an
independent family of random variables.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  second edition, Wiley, 1995, chapter 29.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The sum of squares of independent unit-variance Gaussian coordinates has noncentral
chi-squared law, including the empty family. -/
@[simp]
theorem map_sum_sq_pi_gaussianReal_noncentral (m : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (m i) 1).map (fun x ↦ ∑ i, x i ^ 2) =
      noncentralChiSquaredMeasure (Fintype.card ι) (∑ i, ‖m i‖₊ ^ 2) := by
  classical
  let l : ℝ≥0 := ∑ i, ‖m i‖₊ ^ 2
  have hk : (0 : ℝ) ≤ Fintype.card ι := by positivity
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  have hdom : (0 : ℝ) ∈ interior
      (integrableExpSet id (noncentralChiSquaredMeasure (Fintype.card ι) l)) := by
    rw [integrableExpSet_id_noncentralChiSquaredMeasure hk l]
    split_ifs <;> norm_num
  have hmeas : Measurable (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) := by fun_prop
  apply (TauCeti.Measure.ext_of_mgf hdom ?_).symm
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹)] with t ht
  have ht' : t < (2⁻¹ : ℝ) := ht
  have hb : 0 < 1 - 2 * t := by linarith [ht']
  rw [mgf_id_noncentralChiSquaredMeasure hk l ht',
    mgf_id_map hmeas.aemeasurable,
    mgf_sum_pi (fun _ : ι ↦ fun x : ℝ ↦ x ^ 2)]
  simp_rw [mgf_sq_gaussianReal_one _ ht']
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.rpow_mul_natCast hb.le, ← Real.exp_sum]
  simp only [l, NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs,
    Finset.sum_div, Finset.sum_mul]
  congr 2
  ring

/-- The square of a unit-variance real Gaussian with mean `m` has noncentral chi-squared law with
degree one and noncentrality `m ^ 2`. -/
theorem gaussianReal_map_sq_noncentral (m : ℝ) :
    (gaussianReal m 1).map (fun x : ℝ ↦ x ^ 2) = noncentralChiSquaredMeasure 1 (‖m‖₊ ^ 2) := by
  have hf : (fun x : ℝ ↦ x ^ 2) ∘ MeasurableEquiv.funUnique Unit ℝ =
      fun x ↦ ∑ i, x i ^ 2 := by
    funext x
    simp
  rw [← (measurePreserving_funUnique (gaussianReal m 1) Unit).map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hf,
    map_sum_sq_pi_gaussianReal_noncentral fun _ : Unit ↦ m]
  simp

/-- **Exponential square moments of a Gaussian variable of arbitrary mean.** If `Y` has law
`gaussianReal m v`, then
`𝔼 exp (t * Y ^ 2) = (1 - 2 * t * v) ^ (-1 / 2) * exp (t * m ^ 2 / (1 - 2 * t * v))`. For
`1 ≤ 2 * t * v` the function `exp (t * Y ^ 2)` is not integrable, and both sides are `0` by
convention. -/
theorem _root_.ProbabilityTheory.HasLaw.integral_exp_mul_sq_gaussianReal_noncentral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal m v) P) (t : ℝ) :
    ∫ ω, exp (t * Y ω ^ 2) ∂P =
      (1 - 2 * t * v) ^ (-1 / 2 : ℝ) * exp (t * m ^ 2 / (1 - 2 * t * v)) := by
  have hc : Continuous fun y : ℝ ↦ exp (t * y ^ 2) := by fun_prop
  rw [← Function.comp_def (fun y ↦ exp (t * y ^ 2)), hY.integral_comp hc.aestronglyMeasurable]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  have hs : √(v : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hsq : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  -- `Y` has the law of `√v` times a Gaussian variable of variance one and mean `m / √v`.
  have hZ : HasLaw (√(v : ℝ) * ·) (gaussianReal m v) (gaussianReal (m / √(v : ℝ)) 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_div_cancel₀ m hs]
    congr 1
    ext
    simp [hsq]
  have hmgf : ∫ y, exp (t * y ^ 2) ∂gaussianReal m v =
      mgf (fun x ↦ x ^ 2) (gaussianReal (m / √(v : ℝ)) 1) (t * v) := by
    rw [← hZ.integral_comp hc.aestronglyMeasurable]
    simp only [mgf, Function.comp_def, mul_pow, hsq, mul_assoc]
  rw [hmgf]
  rcases lt_or_ge (t * v) 2⁻¹ with ht | ht
  · have : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
    rw [mgf_sq_gaussianReal_one _ ht, ← mul_assoc, div_pow, hsq]
    congr 2
    field_simp
  · rw [← mgf_id_map (by fun_prop), gaussianReal_map_sq_noncentral,
      mgf_undef (X := id) (not_integrable_exp_mul_noncentralChiSquaredMeasure zero_le_one
        (.inl one_ne_zero) ht),
      ← Real.inv_sqrt_eq_rpow, Real.sqrt_eq_zero_of_nonpos (by linarith), inv_zero, zero_mul]

/-- **Exponential square moments of a Gaussian vector of arbitrary mean.** Under the product of
the laws `gaussianReal (m i) v`, for `2 * t * v ≤ 1`, the expectation `𝔼 exp (t * ∑ i, y i ^ 2)`
is `(1 - 2 * t * v) ^ (-d / 2) * exp (t * (∑ i, m i ^ 2) / (1 - 2 * t * v))`, where `d` is the
number of coordinates. For `2 * t * v > 1` the left side is `0` by convention,
being the integral of a non-integrable function, while the right side need not vanish. -/
theorem integral_exp_mul_sum_sq_pi_gaussianReal_noncentral (m : ι → ℝ) (v : ℝ≥0) {t : ℝ}
    (ht : 2 * t * v ≤ 1) :
    ∫ y, exp (t * ∑ i, y i ^ 2) ∂Measure.pi (fun i ↦ gaussianReal (m i) v) =
      (1 - 2 * t * v) ^ (-(Fintype.card ι / 2 : ℝ)) *
        exp (t * (∑ i, m i ^ 2) / (1 - 2 * t * v)) := by
  have hfac (i : ι) : ∫ y, exp (t * y ^ 2) ∂gaussianReal (m i) v =
      (1 - 2 * t * v) ^ (-1 / 2 : ℝ) * exp (t * m i ^ 2 / (1 - 2 * t * v)) :=
    HasLaw.id.integral_exp_mul_sq_gaussianReal_noncentral t
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun _ y ↦ exp (t * y ^ 2))]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.rpow_mul_natCast (sub_nonneg.2 ht), ← Real.exp_sum]
  congr 2
  · ring
  · rw [Finset.sum_div]

/-- **Laplace transform of the squared norm of a translated Gaussian vector.** Under the product
of the laws `gaussianReal 0 k`, for `0 < 1 + 2 * lam * k`, the expectation
`𝔼 exp (-(lam * ∑ i, (c i + z i) ^ 2))`, as a Lebesgue integral, is
`(1 + 2 * lam * k) ^ (-d / 2) * exp (-(lam / (1 + 2 * lam * k) * ∑ i, c i ^ 2))`, where `d` is the
number of coordinates. The hypothesis holds in particular for `0 ≤ lam`. -/
theorem lintegral_exp_neg_mul_sum_add_sq_pi_gaussianReal (c : ι → ℝ) (k : ℝ≥0) {lam : ℝ}
    (hlam : 0 < 1 + 2 * lam * k) :
    ∫⁻ z, ENNReal.ofReal (exp (-(lam * ∑ i, (c i + z i) ^ 2)))
        ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 k) =
      ENNReal.ofReal ((1 + 2 * lam * k) ^ (-(Fintype.card ι / 2 : ℝ)) *
        exp (-(lam / (1 + 2 * lam * k) * ∑ i, c i ^ 2))) := by
  have hmap : (Measure.pi fun _ : ι ↦ gaussianReal 0 k).map (· + c) =
      Measure.pi fun i ↦ gaussianReal (c i) k := by
    simpa using pi_gaussianReal_map_add_const 0 (fun _ ↦ k) c
  have hint : ∫ y, exp (-lam * ∑ i, y i ^ 2) ∂Measure.pi (fun i ↦ gaussianReal (c i) k) =
      (1 + 2 * lam * k) ^ (-(Fintype.card ι / 2 : ℝ)) *
        exp (-(lam / (1 + 2 * lam * k) * ∑ i, c i ^ 2)) := by
    rw [integral_exp_mul_sum_sq_pi_gaussianReal_noncentral c k (by linarith)]
    have h1 : 1 - 2 * -lam * (k : ℝ) = 1 + 2 * lam * k := by ring
    rw [h1, neg_mul, neg_div, mul_div_right_comm]
  -- The integral is nonzero, so the integrand is integrable.
  have hne : ∫ y, exp (-lam * ∑ i, y i ^ 2) ∂Measure.pi (fun i ↦ gaussianReal (c i) k) ≠ 0 := by
    rw [hint]
    positivity
  rw [← hint, ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero hne)
    (ae_of_all _ fun _ ↦ by positivity), ← hmap, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [Pi.add_apply, add_comm, neg_mul]

/-- The squared norm of an identity-covariance Gaussian has noncentral chi-squared law with
noncentrality the squared norm of its mean. Dimension zero is included. -/
@[simp]
theorem map_norm_sq_multivariateGaussian_noncentral [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m (1 : Matrix ι ι ℝ)).map (fun x ↦ ‖x‖ ^ 2) =
      noncentralChiSquaredMeasure (Fintype.card ι) (‖m‖₊ ^ 2) := by
  have hnorm : (‖m‖₊ ^ 2 : ℝ≥0) = ∑ i, ‖m i‖₊ ^ 2 := by
    apply NNReal.eq
    simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
      EuclideanSpace.real_norm_sq_eq m
  rw [multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop), hnorm,
    ← map_sum_sq_pi_gaussianReal_noncentral (fun i ↦ m i)]
  congr 1
  funext x
  simpa only [Function.comp_apply, WithLp.ofLp_toLp] using
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A finite independent family of unit-variance Gaussians gives a noncentral chi-squared
sum of squares. -/
theorem iIndepFun.hasLaw_sum_sq_gaussianReal_noncentral {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {m : ι → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) 1) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω ^ 2)
      (noncentralChiSquaredMeasure (Fintype.card ι) (∑ i, ‖m i‖₊ ^ 2)) P := by
  classical
  have hmeas : Measurable (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) := by fun_prop
  exact (HasLaw.mk hmeas.aemeasurable (map_sum_sq_pi_gaussianReal_noncentral m)).fun_comp
    (hindep.hasLaw_pi hlaw)

/-- The squared norm of an identity-covariance Gaussian random vector has noncentral
chi-squared law. -/
theorem HasLaw.norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian m (1 : Matrix ι ι ℝ)) P) :
    HasLaw (fun ω ↦ ‖X ω‖ ^ 2)
      (noncentralChiSquaredMeasure (Fintype.card ι) (‖m‖₊ ^ 2)) P :=
  (HasLaw.mk (by fun_prop) (map_norm_sq_multivariateGaussian_noncentral m)).fun_comp hX

end ProbabilityTheory
