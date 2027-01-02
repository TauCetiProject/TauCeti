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

/-!
# Gaussian constructions of noncentral chi-squared laws

A sum of squares of independent unit-variance real Gaussians has noncentral chi-squared law.
Its degree is the number of coordinates and its noncentrality is the sum of squared means.
Equivalently, the squared norm of a Gaussian vector with identity covariance has noncentrality
equal to the squared norm of its mean. The empty coordinate type gives the point mass at zero.
In one dimension, the square of a unit-variance Gaussian with mean `m` has degree one and
noncentrality `m ^ 2`. This gives the exponential moments `𝔼 exp (t * Y ^ 2)` of the square of a
real Gaussian variable `Y` of arbitrary mean and variance, and in particular the value
`(1 - 2 * t * v) ^ (-1 / 2)` for a centred variable of variance `v`. For such a variable and a fixed
vector `x`, the squared norm of `Y • x` is `‖x‖ ^ 2 * Y ^ 2`, so `v` is replaced by `‖x‖ ^ 2 * v`:
`𝔼 exp (t * ‖Y • x‖ ^ 2) = (1 - 2 * t * ‖x‖ ^ 2 * v) ^ (-1 / 2)`.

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

/-- **Exponential square moment of a centred Gaussian variable.** If `Y` has law
`gaussianReal 0 v`, then `𝔼 exp (t * Y ^ 2) = (1 - 2 * t * v) ^ (-1 / 2)`, written with a square
root. When `1 ≤ 2 * t * v` the integrand is not integrable and both sides are `0`. -/
theorem _root_.ProbabilityTheory.HasLaw.integral_exp_mul_sq_gaussianReal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal 0 v) P)
    (t : ℝ) : ∫ ω, exp (t * Y ω ^ 2) ∂P = (√(1 - 2 * t * v))⁻¹ := by
  simpa [Real.inv_sqrt_eq_rpow] using hY.integral_exp_mul_sq_gaussianReal_noncentral t

/-- **Exponential square moment of a multiple of a vector by a centred Gaussian variable.** Let `g`
have law `gaussianReal 0 v`, and let `x` be an element of a type with a real scalar action and a
homogeneous norm, for instance a vector of a real seminormed space. Then
`𝔼 exp (δ * ‖g • x‖ ^ 2) = (1 - 2 * δ * ‖x‖ ^ 2 * v) ^ (-1 / 2)`, written with a square root. When
`1 ≤ 2 * δ * ‖x‖ ^ 2 * v` the integrand is not integrable and both sides are `0`. -/
theorem _root_.ProbabilityTheory.HasLaw.integral_exp_mul_norm_sq_smul_gaussianReal {Ω E : Type*}
    [MeasurableSpace Ω] [Norm E] [SMul ℝ E] [NormSMulClass ℝ E] {P : Measure Ω} {g : Ω → ℝ}
    {v : ℝ≥0} (hg : HasLaw g (gaussianReal 0 v) P) (x : E) (δ : ℝ) :
    ∫ ω, exp (δ * ‖g ω • x‖ ^ 2) ∂P = (√(1 - 2 * δ * ‖x‖ ^ 2 * v))⁻¹ := by
  rw [mul_assoc (2 : ℝ), ← hg.integral_exp_mul_sq_gaussianReal]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring_nf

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
