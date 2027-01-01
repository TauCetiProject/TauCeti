/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Moments.Pi
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Squares of Gaussian variables

This file identifies the square of a standard real Gaussian variable with the chi-squared law
of one degree of freedom. It then combines this identification with independence to prove that
the sum of the squares of a finite independent standard Gaussian family has the chi-squared law
whose degrees of freedom are the cardinality of the family. The empty family is included: both
the empty sum and `chiSquaredMeasure 0` are the point mass at zero.

It also computes the exponential-integrability domain and the moment-generating function of a
weighted square `w * x ^ 2` of a standard Gaussian variable, and of a weighted sum of squares
`∑ j, w j * c j ^ 2` of finitely many independent ones, which is the form a Gaussian quadratic
statistic takes in eigen-coordinates.

These laws identify Gaussian quadratic statistics with chi-squared distributions. In particular,
they provide the scalar foundation for distributional results about Gaussian norms and Gaussian
Gram matrices.

For a unit-variance Gaussian with arbitrary mean `m`, the squared variable has mgf
`(1 - 2 * t) ^ (-1 / 2) * exp (m ^ 2 * t / (1 - 2 * t))` for `t < 1 / 2`.
This also supplies the exponential moments used to identify noncentral Gaussian-square laws.

## Main results

* `TauCeti.Probability.gaussianReal_map_sq` — the square of the standard Gaussian measure is
  `chiSquaredMeasure 1`;
* `TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian` — a finite sum of independent squared
  standard Gaussian variables has the corresponding chi-squared law;
* `TauCeti.Probability.map_sum_sq_pi_gaussianReal` — the same statement at the level of measures
  and for an arbitrary common variance `v`: the sum of squares of the coordinates of a product of
  `gaussianReal 0 v` laws is the chi-squared law scaled by `v`;
* `TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff` and
  `TauCeti.Probability.mgf_mul_sq_gaussianReal` — the exponential moments of `w * x ^ 2` are
  finite exactly when `2 * t * w < 1`, where the moment-generating function is
  `(1 - 2 * t * w) ^ (-1 / 2)`;
* `TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff` and
  `TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal` — the same for a weighted sum of squares of
  independent standard Gaussian coordinates, with the product of the one-dimensional values.
* `ProbabilityTheory.HasLaw.integrable_exp_mul_sq_gaussianReal_iff` — for a centred Gaussian
  variable `Y` of variance `v`, `exp (t * Y ^ 2)` is integrable exactly when `2 * t * v < 1`;
* `TauCeti.Probability.mem_integrableExpSet_sq_sum_mul_pi_gaussianReal_iff` — the exponential
  moments of the square of a linear form `∑ j, b j * c j` are finite exactly when
  `2 * t * ∑ j, b j ^ 2 < 1`.
* `TauCeti.Probability.integrable_exp_mul_pi_gaussianReal_of_le` and
  `TauCeti.Probability.two_mul_mul_sum_sq_lt_one_of_integrable` — the resulting comparison bounds:
  `exp (δ * h)` is integrable when `h` is almost everywhere nonnegative and dominated by `c` times
  the squared Euclidean norm with `2 * δ * c < 1`, and its integrability forces
  `2 * δ * ∑ j, b j ^ 2 < 1` when `h` almost everywhere dominates the squared linear form.
* `TauCeti.Probability.variance_sq_gaussianReal_zero_one` and
  `TauCeti.Probability.variance_sum_mul_sq_pi_gaussianReal` — the square of a standard Gaussian
  variable has variance `2`, and the weighted sum of squares has variance `2 * ∑ j, w j ^ 2`.

The variance results are adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/Geostatistics/VariogramEstimation.lean`
(`integral_variance_sum_mul_sq_pi_gaussianReal`).

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  2nd ed., Wiley (1994), ch. 18; vol. 2, 2nd ed., Wiley (1995), ch. 29.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

namespace Probability

/-- The image of the standard Gaussian law under squaring is the chi-squared law with one degree
of freedom. -/
@[simp]
theorem gaussianReal_map_sq :
    (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2) = chiSquaredMeasure 1 := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  apply Measure.eq_of_cdf
  ext x
  rw [Measure.cdf_map _ _ (by fun_prop),
    cdf_chiSquaredMeasure_eq zero_lt_one]
  by_cases hx : x < 0
  · have hpreimage : (fun y : ℝ ↦ y ^ 2) ⁻¹' Iic x = ∅ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact fun hy ↦ (not_le_of_gt hx) ((sq_nonneg y).trans hy)
    rw [hpreimage, measureReal_empty,
      regularizedGamma_eq_zero_of_nonpos_right (1 / 2) (by linarith)]
  · have hx' : 0 ≤ x := le_of_not_gt hx
    have hpreimage : (fun y : ℝ ↦ y ^ 2) ⁻¹' Iic x = Icc (-√x) √x :=
      Real.setOf_sq_le_eq_Icc hx'
    rw [hpreimage]
    let _ : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    rw [← measureReal_congr (Ioc_ae_eq_Icc (a := -√x) (b := √x)),
      Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith [Real.sqrt_nonneg x]),
      cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one]
    have hneg : -√x / √2 = -(√x / √2) := by ring
    rw [hneg, Real.erf_neg]
    have herf : 0 ≤ √x / √2 := by positivity
    rw [Real.erf_eq_regularizedGamma_half_sq herf]
    rw [div_pow, Real.sq_sqrt hx', Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    ring

/-- The moment-generating function of the square of a unit-variance Gaussian, allowing an
arbitrary mean. -/
@[simp]
theorem mgf_sq_gaussianReal_one (m : ℝ) {t : ℝ} (ht : t < 2⁻¹) :
    mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal m 1) t =
      (1 - 2 * t) ^ (-1 / 2 : ℝ) * exp (m ^ 2 * t / (1 - 2 * t)) := by
  have hb : 0 < 1 - 2 * t := by linarith
  have hcomplete (x : ℝ) :
      -(x - m) ^ 2 / 2 + t * x ^ 2 =
        -((1 - 2 * t) / 2) * (x - m / (1 - 2 * t)) ^ 2 +
          m ^ 2 * t / (1 - 2 * t) := by
    field_simp
    ring
  rw [mgf, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul]
  simp_rw [mul_assoc, ← exp_add, hcomplete, exp_add]
  rw [integral_const_mul, integral_mul_const]
  have hshift : (∫ x : ℝ, exp (-((1 - 2 * t) / 2) *
      (x - m / (1 - 2 * t)) ^ 2)) = sqrt (π / ((1 - 2 * t) / 2)) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self
        (fun x : ℝ ↦ exp (-((1 - 2 * t) / 2) * x ^ 2))
        (-(m / (1 - 2 * t)))).trans (integral_gaussian _)
  rw [hshift]
  have hfactor : (1 / sqrt (2 * π)) * sqrt (π / ((1 - 2 * t) / 2)) =
      (1 - 2 * t) ^ (-1 / 2 : ℝ) := by
    have hdiv : π / ((1 - 2 * t) / 2) = (2 * π) / (1 - 2 * t) := by field_simp
    have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [hdiv, sqrt_div (mul_nonneg (by positivity) pi_pos.le),
      hneg, Real.rpow_neg hb.le, ← sqrt_eq_rpow]
    have hp : sqrt (2 * π) ≠ 0 := ne_of_gt (sqrt_pos.2 (by positivity))
    field_simp
  simpa only [one_div, mul_assoc] using
    congrArg (fun c ↦ c * exp (m ^ 2 * t / (1 - 2 * t))) hfactor

section scalar

variable {w t : ℝ}

/-- The exponential moment of order `t` of `w * x ^ 2` under the standard Gaussian is finite
exactly when `2 * t * w < 1`. -/
@[simp]
theorem mem_integrableExpSet_mul_sq_gaussianReal_iff (w t : ℝ) :
    t ∈ integrableExpSet (fun x ↦ w * x ^ 2) (gaussianReal 0 1) ↔ 2 * t * w < 1 := by
  have key : t ∈ integrableExpSet (fun x ↦ w * x ^ 2) (gaussianReal 0 1) ↔
      t * w ∈ integrableExpSet id (chiSquaredMeasure 1) := by
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    rw [← gaussianReal_map_sq, integrable_map_measure (by fun_prop) (by fun_prop),
      Function.comp_def]
    simp only [mul_assoc]
  rw [key, integrableExpSet_id_chiSquaredMeasure zero_lt_one, Set.mem_Iio]
  constructor <;> intro h <;> linarith

/-- The moment-generating function of `w * x ^ 2` under the standard Gaussian is
`(1 - 2 * t * w) ^ (-1 / 2)` on its domain `2 * t * w < 1`. -/
@[simp]
theorem mgf_mul_sq_gaussianReal (ht : 2 * t * w < 1) :
    mgf (fun x ↦ w * x ^ 2) (gaussianReal 0 1) t = (1 - 2 * t * w) ^ (-1 / 2 : ℝ) := by
  rw [mgf_const_mul, ← mgf_id_map (X := fun x : ℝ ↦ x ^ 2) (by fun_prop), gaussianReal_map_sq,
    mgf_id_chiSquaredMeasure zero_le_one (by linarith), mul_comm w t, ← mul_assoc]
  norm_num

/-- The square of a standard Gaussian variable has variance `2`. -/
@[simp]
theorem variance_sq_gaussianReal_zero_one : Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 1] = 2 := by
  rw [← variance_id_map (by fun_prop), gaussianReal_map_sq,
    variance_id_chiSquaredMeasure zero_le_one, mul_one]

end scalar

section HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}

/-- **Exponential square integrability of a centred Gaussian variable.** If `Y` has law
`gaussianReal 0 v`, then `exp (t * Y ^ 2)` is integrable exactly when `2 * t * v < 1`. -/
theorem _root_.ProbabilityTheory.HasLaw.integrable_exp_mul_sq_gaussianReal_iff
    (hY : HasLaw Y (gaussianReal 0 v) P) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * Y ω ^ 2)) P ↔ 2 * t * v < 1 := by
  have hc : Continuous fun y : ℝ ↦ exp (t * y ^ 2) := by fun_prop
  -- `Y` has the law of `√v` times a standard Gaussian variable.
  have hZ : HasLaw (√(v : ℝ) * ·) (gaussianReal 0 v) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussianReal_zero_one_map_const_mul _ (Real.sq_sqrt v.coe_nonneg)⟩
  rw [← mem_integrableExpSet_mul_sq_gaussianReal_iff, integrableExpSet, Set.mem_ofPred_eq,
    ← Function.comp_def (fun y ↦ exp (t * y ^ 2)), hY.integrable_comp_iff hc.aestronglyMeasurable,
    ← hZ.integrable_comp_iff hc.aestronglyMeasurable]
  simp [Function.comp_def, mul_pow]

end HasLaw

section pi

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {t : ℝ}

/-- The exponential moment of order `t` of the weighted sum of squares `∑ j, w j * c j ^ 2` of
independent standard Gaussian coordinates is finite exactly when `2 * t * w j < 1` for every
`j`. -/
@[simp]
theorem mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff (w : ι → ℝ) (t : ℝ) :
    t ∈ integrableExpSet (fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ↔
      ∀ j, 2 * t * w j < 1 := by
  rw [integrableExpSet_sum_pi fun j (u : ℝ) ↦ w j * u ^ 2, Set.mem_iInter]
  simp only [mem_integrableExpSet_mul_sq_gaussianReal_iff]

/-- The exponential moment of order `t` of the squared linear form `(∑ j, b j * c j) ^ 2` of
independent standard Gaussian coordinates is finite exactly when `2 * t * ∑ j, b j ^ 2 < 1`: the
linear form is a centered Gaussian of variance `∑ j, b j ^ 2`. -/
@[simp]
theorem mem_integrableExpSet_sq_sum_mul_pi_gaussianReal_iff (b : ι → ℝ) (t : ℝ) :
    t ∈ integrableExpSet (fun c : ι → ℝ ↦ (∑ j, b j * c j) ^ 2)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ↔
      2 * t * ∑ j, b j ^ 2 < 1 := by
  have hb : 0 ≤ ∑ j, b j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have key : t ∈ integrableExpSet (fun c : ι → ℝ ↦ (∑ j, b j * c j) ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ↔
      t ∈ integrableExpSet (fun z ↦ (∑ j, b j ^ 2) * z ^ 2) (gaussianReal 0 1) := by
    have hd : IdentDistrib (fun c : ι → ℝ ↦ ∑ j, b j * c j) (fun z ↦ √(∑ j, ‖b j‖ ^ 2) * z)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨(by fun_prop : Continuous fun c : ι → ℝ ↦ ∑ j, b j * c j).aemeasurable, by fun_prop,
        map_sum_mul_pi_gaussianReal b⟩
    have hi := (hd.comp (u := fun y ↦ exp (t * y ^ 2)) (by fun_prop)).integrable_iff
    simp only [integrableExpSet, Set.mem_ofPred_eq, Function.comp_def, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hb] at hi ⊢
    exact hi
  rw [key, mem_integrableExpSet_mul_sq_gaussianReal_iff]

/-- A function `h` of independent standard Gaussian coordinates that is almost everywhere
nonnegative and almost everywhere dominated by `c` times their squared Euclidean norm has
`exp (δ * h)` integrable when `2 * δ * c < 1`. -/
theorem integrable_exp_mul_pi_gaussianReal_of_le {h : (ι → ℝ) → ℝ}
    (hh : AEMeasurable h (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (h0 : ∀ᵐ u ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1), 0 ≤ h u) {c δ : ℝ}
    (hb : ∀ᵐ u ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1), h u ≤ c * ∑ j, u j ^ 2)
    (hc : 2 * δ * c < 1) :
    Integrable (fun u ↦ exp (δ * h u)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact integrable_exp_mul_of_ge δ 0 hδ hh h0
  · refine integrable_exp_of_ae_le_add (hh.const_mul δ)
      ((mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff (fun _ ↦ c) δ).2 fun _ ↦ hc) 0
      (hb.mono fun u hu ↦ ?_)
    simpa only [add_zero, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left hu hδ.le

/-- If `exp (δ * h)` is integrable for independent standard Gaussian coordinates and `h`
almost everywhere dominates the square of the linear form with coefficients `b`, then
`2 * δ * ∑ j, b j ^ 2 < 1`. -/
theorem two_mul_mul_sum_sq_lt_one_of_integrable {h : (ι → ℝ) → ℝ} {δ : ℝ}
    (hint : Integrable (fun u ↦ exp (δ * h u)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (b : ι → ℝ)
    (hb : ∀ᵐ u ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1), (∑ j, b j * u j) ^ 2 ≤ h u) :
    2 * δ * ∑ j, b j ^ 2 < 1 := by
  rcases le_or_gt δ 0 with hδ | hδ
  · nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (b j)]
  refine (mem_integrableExpSet_sq_sum_mul_pi_gaussianReal_iff b δ).1 ?_
  exact integrable_exp_of_ae_le_add
    (by fun_prop : Measurable fun u : ι → ℝ ↦ δ * (∑ j, b j * u j) ^ 2).aemeasurable hint 0
    (hb.mono fun u hu ↦ by simpa only [add_zero] using mul_le_mul_of_nonneg_left hu hδ.le)

/-- The moment-generating function of the weighted sum of squares `∑ j, w j * c j ^ 2` of
independent standard Gaussian coordinates is `∏ j, (1 - 2 * t * w j) ^ (-1 / 2)` on its
domain. -/
@[simp]
theorem mgf_sum_mul_sq_pi_gaussianReal (ht : ∀ j, 2 * t * w j < 1) :
    mgf (fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) t =
      ∏ j, (1 - 2 * t * w j) ^ (-1 / 2 : ℝ) := by
  rw [mgf_sum_pi fun j (u : ℝ) ↦ w j * u ^ 2]
  exact Finset.prod_congr rfl fun j _ ↦ mgf_mul_sq_gaussianReal (ht j)

/-- The variance of the weighted sum of squares `∑ j, w j * c j ^ 2` of independent standard
Gaussian coordinates is `2 * ∑ j, w j ^ 2`. -/
@[simp]
theorem variance_sum_mul_sq_pi_gaussianReal (w : ι → ℝ) :
    Var[fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2; Measure.pi fun _ : ι ↦ gaussianReal 0 1] =
      2 * ∑ j, w j ^ 2 := by
  have hmem : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
    have hpoly : MemLp (fun x : ℝ ↦ Polynomial.eval x (Polynomial.X ^ 2 : Polynomial ℝ)) 2
        (gaussianReal 0 1) := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2) (by simp)
    simp_rw [Polynomial.eval_pow, Polynomial.eval_X] at hpoly
    exact hpoly
  have h := variance_sum_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
    (X := fun j (x : ℝ) ↦ w j * x ^ 2) fun j ↦ hmem.const_mul (w j)
  have hfun : (∑ j, fun c : ι → ℝ ↦ w j * c j ^ 2) = fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2 :=
    funext fun c ↦ Finset.sum_apply c Finset.univ _
  rw [hfun] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [variance_const_mul, variance_sq_gaussianReal_zero_one, mul_comm]

/-- The square of a coordinate of a standard Gaussian vector is integrable. -/
private theorem integrable_eval_sq_pi_gaussianReal (j : ι) :
    Integrable (fun c : ι → ℝ ↦ c j ^ 2) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) j)).integrable_sq

/-- The weighted sum of squares `∑ j, w j * c j ^ 2` of independent standard Gaussian coordinates
is integrable. -/
theorem integrable_sum_mul_sq_pi_gaussianReal (w : ι → ℝ) :
    Integrable (fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  integrable_finsetSum _ fun j _ ↦ (integrable_eval_sq_pi_gaussianReal j).const_mul _

/-- The mean of the weighted sum of squares `∑ j, w j * c j ^ 2` of independent standard Gaussian
coordinates is `∑ j, w j`. -/
@[simp]
theorem integral_sum_mul_sq_pi_gaussianReal (w : ι → ℝ) :
    ∫ c : ι → ℝ, ∑ j, w j * c j ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = ∑ j, w j := by
  rw [integral_finsetSum _ fun j _ ↦ (integrable_eval_sq_pi_gaussianReal j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  simp [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) j).hasLaw.integral_sq_gaussianReal]

/-- **An upper tail bound for weighted sums of Gaussian squares.** For weights `w j ∈ [0, 1]`, the
weighted sum of squares of independent standard Gaussian coordinates is at least `s` with
probability at most `exp ((∑ j, w j) / 2 - s / 4)`.

The tail bound is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Learning/KernelAndClustering.lean` (`pi_tail_le`). -/
theorem measureReal_le_sum_mul_sq_pi_gaussianReal_le {w : ι → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∀ j, w j ≤ 1) (s : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real {c | s ≤ ∑ j, w j * c j ^ 2} ≤
      Real.exp ((∑ j, w j) / 2 - s / 4) := by
  have hlt (j : ι) : 2 * (1 / 4) * w j < 1 := by linarith [hw1 j]
  -- each factor of the moment-generating function at `1 / 4` is at most `exp (w j / 2)`
  have hfac (j : ι) : (1 - 2 * (1 / 4) * w j) ^ (-1 / 2 : ℝ) ≤ Real.exp (w j / 2) := by
    rw [show 2 * (1 / 4) * w j = w j / 2 by ring]
    exact Real.one_sub_rpow_neg_half_le_exp (by linarith [hw0 j]) (by linarith [hw1 j])
  refine (measure_ge_le_exp_mul_mgf s (by norm_num)
    ((mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w (1 / 4)).2 hlt)).trans ?_
  rw [mgf_sum_mul_sq_pi_gaussianReal hlt]
  calc Real.exp (-(1 / 4) * s) * ∏ j, (1 - 2 * (1 / 4) * w j) ^ (-1 / 2 : ℝ)
      ≤ Real.exp (-(1 / 4) * s) * ∏ j, Real.exp (w j / 2) := by
        gcongr with j
        · exact fun j _ ↦ Real.rpow_nonneg (by linarith [hlt j]) _
        · exact hfac j
    _ = Real.exp ((∑ j, w j) / 2 - s / 4) := by
        rw [← Real.exp_sum, ← Finset.sum_div, ← Real.exp_add]
        congr 1
        ring

end pi

variable {Omega iota : Type*} [MeasurableSpace Omega] [Fintype iota] {P : Measure Omega}
  {X : iota → Omega → ℝ}

/-- A finite sum of squares of independent standard Gaussian variables has the chi-squared law
with one degree of freedom per variable. This includes an empty index type, when both sides are
the point mass at zero. -/
theorem iIndepFun.hasLaw_sum_sq_gaussian (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    HasLaw (fun omega ↦ ∑ i, X i omega ^ 2) (chiSquaredMeasure (Fintype.card iota)) P := by
  have hsquareLaw :
      HasLaw (fun x : ℝ ↦ x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussianReal_map_sq⟩
  have hlawSq (i : iota) :
      HasLaw (fun omega ↦ X i omega ^ 2) (chiSquaredMeasure 1) P := by
    simpa [Function.comp_def] using hsquareLaw.comp (hlaw i)
  have hindepSq : iIndepFun (fun i omega ↦ X i omega ^ 2) P := by
    simpa [Function.comp_def] using
      hindep.comp (fun (_ : iota) (x : ℝ) ↦ x ^ 2) (fun _ ↦ by fun_prop)
  simpa using iIndepFun.hasLaw_sum_chiSquared hindepSq hlawSq

/-- **The law of a sum of squared centred Gaussian coordinates of common variance.** Pushing a
finite product of `gaussianReal 0 v` laws forward by the sum of the squared coordinates gives the
chi-squared law with one degree of freedom per coordinate, scaled by `v`. For an empty index type
both sides are the point mass at zero. -/
theorem map_sum_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ℝ≥0) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 v).map (fun y ↦ ∑ i, y i ^ 2) =
      (chiSquaredMeasure (Fintype.card ι)).map ((v : ℝ) * ·) := by
  have hstd : (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map (fun y ↦ ∑ i, y i ^ 2) =
      chiSquaredMeasure (Fintype.card ι) := by
    have hindep : iIndepFun (fun (i : ι) (y : ι → ℝ) ↦ y i)
        (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    exact (iIndepFun.hasLaw_sum_sq_gaussian hindep fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩).map_eq
  have hcomp : (fun y : ι → ℝ ↦ ∑ i, y i ^ 2) ∘ (fun y : ι → ℝ ↦ √(v : ℝ) • y) =
      ((v : ℝ) * ·) ∘ fun y : ι → ℝ ↦ ∑ i, y i ^ 2 := by
    funext y
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt v.coe_nonneg, Finset.mul_sum]
  rw [pi_gaussianReal_zero_eq_map_smul, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hstd]

end Probability

end TauCeti
