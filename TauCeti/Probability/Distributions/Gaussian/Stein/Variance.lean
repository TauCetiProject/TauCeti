/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Factor
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Concentration.Poincare.Gaussian.ContDiff
import TauCeti.Probability.Distributions.Gaussian.Defect
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# The distance of the Gaussian Stein factor from the variance

Let `Z` be a standard Gaussian vector on a finite-dimensional real inner product space `E` and
`g : E → ℝ` a centred `C²` function whose second derivative grows at most polynomially. Its Stein
factor `T_g = TauCeti.Probability.gaussianSteinFactor g` has mean `v = E g(Z)²`, and this file
bounds its distance from the mean:

`E|v - T_g(Z)| ≤ (3/2) (E‖∇²g(Z)‖⁴)^{1/4} (E‖∇g(Z)‖⁴)^{1/4}`.

Through the covariance representation `E[g(Z) φ(g(Z))] = E[φ'(g(Z)) T_g(Z)]` of
`ContDiff.integral_mul_comp_stdGaussian`, this is the quantity that the Stein bounds turn into
second-order Poincaré inequalities: bounds on the distance from the law of `g(Z)` to the centred
normal law of variance `v`.

## Main results

* `TauCeti.Probability.contDiff_gaussianSteinFactor`: the Stein factor of `g` is `C¹`.
* `TauCeti.Probability.integral_norm_fderiv_gaussianSteinFactor_sq_le`:
  `E‖∇T_g(Z)‖² ≤ (9/4) √E‖∇²g(Z)‖⁴ √E‖∇g(Z)‖⁴`.
* `TauCeti.Probability.integral_abs_sub_gaussianSteinFactor_le`: the bound on `E|v - T_g(Z)|`.

## Implementation notes

Write `Z_t = e^{-t} x + √(1 - e^{-2t}) Y`, so that
`T_g(x) = ∫₀^∞ e^{-t} E⟪∇g(x), ∇g(Z_t)⟫ dt`. As a single integral over `(0, ∞) × E` this may be
differentiated under the integral sign, and
`‖∇T_g(x)‖ ≤ ‖∇²g(x)‖ ∫₀^∞ e^{-t} E‖∇g(Z_t)‖ dt + ‖∇g(x)‖ ∫₀^∞ e^{-2t} E‖∇²g(Z_t)‖ dt`.
The two weighted Mehler averages on the right are controlled in `L⁴` by Hölder's inequality in
`(t, Y)` and the invariance of the standard Gaussian law under `x ↦ Z_t`
(`TauCeti.Probability.integral_comp_smul_add_sqrt_smul_stdGaussian`); the weights have total mass
`1` and `1/2`. With the Cauchy–Schwarz inequality this gives the bound on `E‖∇T_g(Z)‖²`. Finally
`E T_g(Z) = v` by the covariance representation with `φ = id`, and the Poincaré inequality
`ContDiff.variance_le_integral_norm_fderiv_sq_stdGaussian` bounds `E(v - T_g(Z))²`.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012,
  Proposition 5.3.10 and its proof, pp. 107–108.
* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probab.
  Theory Related Fields 143 (2009), 1–40.
* I. Nourdin, G. Peccati and G. Reinert, *Second order Poincaré inequalities and CLTs on Wiener
  space*, J. Funct. Anal. 257 (2009), 593–609.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section MehlerAverage

variable {w : ℝ → ℝ} {f : E → ℝ} {C : ℝ} {m : ℕ}

/-- The weighted Mehler average `∫₀^∞ w(t) E f(e^{-t} x + √(1 - e^{-2t}) Y) dt`, as an integral
over `(0, ∞) × E`. -/
private def mehlerAvg (w : ℝ → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ p : ℝ × E, w p.1 * f (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)
    ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)

omit [BorelSpace E] in
private lemma ae_pos_fst :
    ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E), 0 < p.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The growth bound for the integrand of the Mehler average. -/
private lemma abs_mul_comp_le (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, 0 ≤ t → w t ≤ exp (-t))
    (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    |w t * f (exp (-t) • x + √(1 - exp (-(2 * t))) • y)| ≤
      C * (exp (-t) * ((1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m)) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hfC 0)
  rw [abs_mul, abs_of_nonneg (hw0 t)]
  calc w t * |f (exp (-t) • x + √(1 - exp (-(2 * t))) • y)|
      ≤ exp (-t) * (C * (1 + ‖exp (-t) • x + √(1 - exp (-(2 * t))) • y‖) ^ m) :=
        mul_le_mul (hw1 t ht) (hfC _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp (-t) * (C * ((1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m)) := by
        gcongr
        exact one_add_norm_smul_add_smul_pow_le (abs_exp_neg_le_one ht)
          (abs_sqrt_one_sub_exp_le_one _) x y m
    _ = C * (exp (-t) * ((1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m)) := by ring

private lemma integrable_mehlerAvg_integrand (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∀ t, 0 ≤ t → w t ≤ exp (-t)) (hf : Measurable f)
    (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) (x : E) :
    Integrable (fun p : ℝ × E ↦ w p.1 * f (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) := by
  refine ((((integrableOn_exp_neg_Ioi 0).mul_prod
    (IsGaussian.integrable_one_add_norm_pow (μ := stdGaussian E) m)).const_mul
      ((1 + ‖x‖) ^ m)).const_mul C).mono' (by fun_prop) ?_
  filter_upwards [ae_pos_fst] with p hp
  rw [Real.norm_eq_abs]
  refine (abs_mul_comp_le hw0 hw1 hfC hp.le x p.2).trans_eq ?_
  ring

private lemma integrable_mehlerAvg_integrand_prod (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∀ t, 0 ≤ t → w t ≤ exp (-t)) (hf : Measurable f)
    (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) :
    Integrable (fun z : E × (ℝ × E) ↦
        w z.2.1 * f (exp (-z.2.1) • z.1 + √(1 - exp (-(2 * z.2.1))) • z.2.2))
      ((stdGaussian E).prod ((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E))) := by
  refine (((IsGaussian.integrable_one_add_norm_pow (μ := stdGaussian E) m).mul_prod
    ((integrableOn_exp_neg_Ioi 0).mul_prod
      (IsGaussian.integrable_one_add_norm_pow (μ := stdGaussian E) m))).const_mul C).mono'
    (by fun_prop) ?_
  have hpos : ∀ᵐ z ∂(stdGaussian E).prod ((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)),
      0 < z.2.1 := Measure.quasiMeasurePreserving_snd.ae ae_pos_fst
  filter_upwards [hpos] with z hz
  rw [Real.norm_eq_abs]
  refine (abs_mul_comp_le hw0 hw1 hfC hz.le z.1 z.2.2).trans_eq ?_
  ring

omit [BorelSpace E] in
private lemma integral_mul_fst :
    ∫ p : ℝ × E, w p.1 ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E) =
      ∫ t in Ioi 0, w t := by
  rw [integral_fun_fst, probReal_univ, one_smul]

/-- **Invariance of the Gaussian law under the Mehler average.** -/
private lemma integral_mehlerAvg (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∀ t, 0 ≤ t → w t ≤ exp (-t)) (hf : Measurable f)
    (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) :
    ∫ x, mehlerAvg w f x ∂stdGaussian E = (∫ t in Ioi 0, w t) * ∫ x, f x ∂stdGaussian E := by
  set γ := stdGaussian E
  set ν := volume.restrict (Ioi (0 : ℝ))
  have hI := integrable_mehlerAvg_integrand_prod hw hw0 hw1 hf hfC
  have hfi (t : ℝ) (ht : 0 ≤ t) : Integrable
      (fun q : E × E ↦ f (exp (-t) • q.1 + √(1 - exp (-(2 * t))) • q.2)) (γ.prod γ) := by
    refine AEStronglyMeasurable.integrable_prod_of_isGaussian_of_norm_le (M := C) (m := m)
      (n := m) (hf.comp (by fun_prop)).aestronglyMeasurable fun q ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hfC _).trans (mul_le_mul_of_nonneg_left (one_add_norm_smul_add_smul_pow_le
      (abs_exp_neg_le_one ht) (abs_sqrt_one_sub_exp_le_one _) q.1 q.2 m)
      (by simpa using (abs_nonneg _).trans (hfC 0)))
  calc ∫ x, mehlerAvg w f x ∂γ
      = ∫ p, ∫ x, w p.1 * f (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2) ∂γ ∂ν.prod γ :=
        integral_integral_swap hI
    _ = ∫ t, ∫ y, ∫ x, w t * f (exp (-t) • x + √(1 - exp (-(2 * t))) • y) ∂γ ∂γ ∂ν :=
        integral_prod _ hI.integral_prod_right
    _ = ∫ t, w t * ∫ x, f x ∂γ ∂ν := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        simp_rw [integral_const_mul]
        rw [← integral_prod_symm _ (hfi t (le_of_lt ht)),
          show exp (-(2 * t)) = exp (-t) ^ 2 by rw [sq, ← exp_add]; ring_nf,
          integral_comp_smul_add_sqrt_smul_stdGaussian (abs_exp_neg_le_one (le_of_lt ht))
            hf.aestronglyMeasurable]
    _ = (∫ t in Ioi 0, w t) * ∫ x, f x ∂γ := integral_mul_const _ _

private lemma stronglyMeasurable_mehlerAvg (hw : Measurable w) (hf : Measurable f) :
    StronglyMeasurable (mehlerAvg w f) :=
  StronglyMeasurable.integral_prod_right (f := fun (x : E) (p : ℝ × E) ↦
    w p.1 * f (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2))
    (by fun_prop : Measurable _).stronglyMeasurable

/-- The Mehler average of a function of polynomial growth grows polynomially, at the same rate. -/
private lemma abs_mehlerAvg_le (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∀ t, 0 ≤ t → w t ≤ exp (-t)) (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) (x : E) :
    |mehlerAvg w f x| ≤ C * (∫ p : ℝ × E, exp (-p.1) * (1 + ‖p.2‖) ^ m
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) * (1 + ‖x‖) ^ m := by
  have hint := (((integrableOn_exp_neg_Ioi 0).mul_prod
    (IsGaussian.integrable_one_add_norm_pow (μ := stdGaussian E) m)).const_mul
      ((1 + ‖x‖) ^ m)).const_mul C
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint ?_).trans_eq ?_
  · filter_upwards [ae_pos_fst] with p hp
    rw [Real.norm_eq_abs]
    refine (abs_mul_comp_le hw0 hw1 hfC hp.le x p.2).trans_eq ?_
    ring
  · rw [integral_const_mul, integral_const_mul]
    ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_pow_four_le (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) (x : E) :
    |f x ^ 4| ≤ C ^ 4 * (1 + ‖x‖) ^ (m * 4) := by
  rw [abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hfC x) 4

/-- **Hölder's inequality for the Mehler average** of a nonnegative function, at the fourth
power: `(A_w f)⁴ ≤ (∫ w)³ A_w (f⁴)`. -/
private lemma mehlerAvg_pow_four_le (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∀ t, 0 ≤ t → w t ≤ exp (-t)) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) (x : E) :
    mehlerAvg w f x ^ 4 ≤
      (∫ t in Ioi 0, w t) ^ 3 * mehlerAvg w (fun z ↦ f z ^ 4) x := by
  have hfC4 := abs_pow_four_le hfC
  have h1 : Integrable (fun p : ℝ × E ↦ w p.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) := by
    simpa using integrable_mehlerAvg_integrand (f := fun _ ↦ (1 : ℝ)) (C := 1) (m := 0) hw hw0
      hw1 measurable_const (by simp) x
  have h4 := integrable_mehlerAvg_integrand hw hw0 hw1 (hf.pow_const 4) hfC4 x
  have hH := integral_rpow_mul_rpow_le (.of_forall fun (p : ℝ × E) ↦ hw0 p.1)
    (.of_forall fun (p : ℝ × E) ↦ mul_nonneg (hw0 p.1) (pow_nonneg (hf0 _) 4)) h1 h4
    (p := 3 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hpt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ^ (3 / 4 : ℝ) * (a * b ^ 4) ^ (1 / 4 : ℝ) = a * b := by
    rw [Real.mul_rpow ha (by positivity), ← mul_assoc, ← Real.rpow_add' ha (by norm_num),
      show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hb (by norm_num)]
    norm_num
  simp_rw [hpt _ _ (hw0 _) (hf0 _)] at hH
  rw [integral_mul_fst] at hH
  have hS : 0 ≤ mehlerAvg w f x :=
    integral_nonneg fun p ↦ mul_nonneg (hw0 _) (hf0 _)
  have hA : 0 ≤ ∫ t in Ioi 0, w t := setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hw0 t
  have hB : 0 ≤ mehlerAvg w (fun z ↦ f z ^ 4) x :=
    integral_nonneg fun p ↦ mul_nonneg (hw0 _) (pow_nonneg (hf0 _) 4)
  calc mehlerAvg w f x ^ 4
      ≤ ((∫ t in Ioi 0, w t) ^ (3 / 4 : ℝ) *
          mehlerAvg w (fun z ↦ f z ^ 4) x ^ (1 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hS hH 4
    _ = (∫ t in Ioi 0, w t) ^ 3 * mehlerAvg w (fun z ↦ f z ^ 4) x := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA, ← Real.rpow_natCast
          (_ ^ (1 / 4 : ℝ)), ← Real.rpow_mul hB]
        norm_num

/-- The fourth moment of a Mehler average: `E (A_w f)(Z)⁴ ≤ (∫ w)⁴ E f(Z)⁴`, and the left side is
finite. -/
private lemma integral_mehlerAvg_pow_four_le (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∀ t, 0 ≤ t → w t ≤ exp (-t)) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfC : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) :
    Integrable (fun x ↦ mehlerAvg w f x ^ 4) (stdGaussian E) ∧
      ∫ x, mehlerAvg w f x ^ 4 ∂stdGaussian E ≤
        (∫ t in Ioi 0, w t) ^ 4 * ∫ x, f x ^ 4 ∂stdGaussian E := by
  have hfC4 := abs_pow_four_le hfC
  have hi : Integrable (fun x ↦ mehlerAvg w f x ^ 4) (stdGaussian E) := by
    refine IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      ((stronglyMeasurable_mehlerAvg hw hf).aestronglyMeasurable.pow 4) (m := m * 4)
      (C := (C * ∫ p : ℝ × E, exp (-p.1) * (1 + ‖p.2‖) ^ m
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) ^ 4) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_mehlerAvg_le hw0 hw1 hfC x) 4
  have hi' : Integrable (mehlerAvg w (fun z ↦ f z ^ 4)) (stdGaussian E) :=
    IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      (stronglyMeasurable_mehlerAvg hw (hf.pow_const 4)).aestronglyMeasurable
      (abs_mehlerAvg_le hw0 hw1 hfC4)
  refine ⟨hi, ?_⟩
  calc _ ≤ ∫ x, (∫ t in Ioi 0, w t) ^ 3 * mehlerAvg w (fun z ↦ f z ^ 4) x ∂stdGaussian E :=
        integral_mono hi (hi'.const_mul _) (mehlerAvg_pow_four_le hw hw0 hw1 hf hf0 hfC)
    _ = _ := by
        rw [integral_const_mul, integral_mehlerAvg hw hw0 hw1 (hf.pow_const 4) hfC4]
        ring

end MehlerAverage

section Derivative

variable {g : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative in `x` of the integrand `e^{-t} ⟪∇g(x), ∇g(e^{-t} x + √(1 - e^{-2t}) y)⟫` of
the Stein factor, at `p = (t, y)`. -/
private def steinFactorDeriv (g : E → ℝ) (x : E) (p : ℝ × E) : E →L[ℝ] ℝ :=
  exp (-p.1) • ((innerSL ℝ (gradient g (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2))).comp
      (fderiv ℝ (gradient g) x) +
    exp (-p.1) • (innerSL ℝ (gradient g x)).comp
      (fderiv ℝ (gradient g) (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_steinFactor_integrand (hg : ContDiff ℝ 2 g)
    (p : ℝ × E) (x : E) :
    HasFDerivAt (fun x ↦ exp (-p.1) *
        ⟪gradient g x, gradient g (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)⟫)
      (steinFactorDeriv g x p) x := by
  have hd : Differentiable ℝ (gradient g) :=
    (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h2 : HasFDerivAt (fun x ↦ gradient g (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2))
      ((fderiv ℝ (gradient g) (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)).comp
        (exp (-p.1) • ContinuousLinearMap.id ℝ E)) x :=
    (hd _).hasFDerivAt.comp x (((hasFDerivAt_id x).const_smul (exp (-p.1))).add_const _)
  have h1 : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) x) x := (hd x).hasFDerivAt
  refine ((h1.inner ℝ h2).const_mul (exp (-p.1))).congr_fderiv ?_
  ext v
  simp [steinFactorDeriv, fderivInnerCLM_apply, inner_smul_right]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_steinFactorDeriv_le (x : E) (p : ℝ × E) :
    ‖steinFactorDeriv g x p‖ ≤ exp (-p.1) *
      (‖gradient g (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)‖ *
          ‖fderiv ℝ (gradient g) x‖ +
        exp (-p.1) * (‖gradient g x‖ *
          ‖fderiv ℝ (gradient g) (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)‖)) := by
  rw [steinFactorDeriv, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (exp_pos _).le
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])
  · rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
      (by rw [innerSL_apply_norm])) (exp_pos _).le

omit [MeasurableSpace E] [BorelSpace E] in
/-- The growth bound for `steinFactorDeriv`. -/
private lemma norm_steinFactorDeriv_le_mul {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) (x : E) {p : ℝ × E}
    (hp : 0 ≤ p.1) :
    ‖steinFactorDeriv g x p‖ ≤
      2 * K ^ 2 * (exp (-p.1) * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖p.2‖) ^ k)) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hG 0)
  set z := exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2
  set A := (1 + ‖x‖) ^ k
  set B := (1 + ‖p.2‖) ^ k
  have hz : (1 + ‖z‖) ^ k ≤ A * B := one_add_norm_smul_add_smul_pow_le (abs_exp_neg_le_one hp)
    (abs_sqrt_one_sub_exp_le_one _) x p.2 k
  have hGz : ‖gradient g z‖ ≤ K * (A * B) := (hG z).trans (mul_le_mul_of_nonneg_left hz hK)
  have hHz : ‖fderiv ℝ (gradient g) z‖ ≤ K * (A * B) :=
    (hH z).trans (mul_le_mul_of_nonneg_left hz hK)
  have he : exp (-p.1) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h1 : ‖gradient g z‖ * ‖fderiv ℝ (gradient g) x‖ ≤ K * (A * B) * (K * A) :=
    mul_le_mul hGz (hH x) (norm_nonneg _) (by positivity)
  have h2 : exp (-p.1) * (‖gradient g x‖ * ‖fderiv ℝ (gradient g) z‖) ≤ K * A * (K * (A * B)) :=
    calc exp (-p.1) * (‖gradient g x‖ * ‖fderiv ℝ (gradient g) z‖)
        ≤ 1 * (‖gradient g x‖ * ‖fderiv ℝ (gradient g) z‖) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ K * A * (K * (A * B)) := by
          rw [one_mul]
          exact mul_le_mul (hG x) hHz (norm_nonneg _) (by positivity)
  calc ‖steinFactorDeriv g x p‖ ≤ exp (-p.1) * (‖gradient g z‖ * ‖fderiv ℝ (gradient g) x‖ +
        exp (-p.1) * (‖gradient g x‖ * ‖fderiv ℝ (gradient g) z‖)) :=
        norm_steinFactorDeriv_le x p
    _ ≤ exp (-p.1) * (K * (A * B) * (K * A) + K * A * (K * (A * B))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (exp_pos _).le
    _ = 2 * K ^ 2 * (exp (-p.1) * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖p.2‖) ^ k)) := by
        simp only [A, B]
        ring

private lemma integrable_steinFactor_integrand {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k) (x : E) :
    Integrable (fun p : ℝ × E ↦ exp (-p.1) *
      ⟪gradient g x, gradient g (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)⟫)
        ((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) :=
  integrable_mehlerAvg_integrand (w := fun t ↦ exp (-t))
    (f := fun z ↦ ⟪gradient g x, gradient g z⟫) (C := ‖gradient g x‖ * K) (m := k)
    (by fun_prop) (fun t ↦ (exp_pos _).le) (fun _ _ ↦ le_rfl) (by fun_prop) (fun z ↦ by
      rw [← Real.norm_eq_abs, mul_assoc]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hG z) (norm_nonneg _))) x

/-- The Stein factor as a single integral over `(0, ∞) × E`. -/
private lemma gaussianSteinFactor_eq_integral_prod {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k) (x : E) :
    gaussianSteinFactor g x = ∫ p : ℝ × E, exp (-p.1) *
      ⟪gradient g x, gradient g (exp (-p.1) • x + √(1 - exp (-(2 * p.1))) • p.2)⟫
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E) := by
  rw [integral_prod _ (integrable_steinFactor_integrand hG x), gaussianSteinFactor_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (integral_const_mul _ _).symm

omit [BorelSpace E] in
/-- The bound dominating `steinFactorDeriv g x` for `x` in the unit ball around `x₀`. -/
private lemma ae_norm_steinFactorDeriv_le {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) (x₀ : E) :
    ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E), ∀ x ∈ Metric.ball x₀ 1,
      ‖steinFactorDeriv g x p‖ ≤
        2 * K ^ 2 * (2 + ‖x₀‖) ^ (2 * k) * (exp (-p.1) * (1 + ‖p.2‖) ^ k) := by
  filter_upwards [ae_pos_fst] with p hp x hx
  have hx' : 1 + ‖x‖ ≤ 2 + ‖x₀‖ := by
    have := norm_le_insert' x x₀
    rw [Metric.mem_ball, dist_eq_norm] at hx
    linarith
  refine (norm_steinFactorDeriv_le_mul hG hH x hp.le).trans ?_
  calc 2 * K ^ 2 * (exp (-p.1) * ((1 + ‖x‖) ^ (2 * k) * (1 + ‖p.2‖) ^ k))
      ≤ 2 * K ^ 2 * (exp (-p.1) * ((2 + ‖x₀‖) ^ (2 * k) * (1 + ‖p.2‖) ^ k)) := by gcongr
    _ = 2 * K ^ 2 * (2 + ‖x₀‖) ^ (2 * k) * (exp (-p.1) * (1 + ‖p.2‖) ^ k) := by ring

private lemma integrable_steinFactorDeriv_bound (k : ℕ) (c : ℝ) :
    Integrable (fun p : ℝ × E ↦ c * (exp (-p.1) * (1 + ‖p.2‖) ^ k))
      ((volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) :=
  ((integrableOn_exp_neg_Ioi 0).mul_prod
    (IsGaussian.integrable_one_add_norm_pow (μ := stdGaussian E) k)).const_mul c

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_steinFactorDeriv (hg : ContDiff ℝ 2 g) :
    Continuous (fun q : E × (ℝ × E) ↦ steinFactorDeriv g q.1 q.2) := by
  have hgc : Continuous (gradient g) := hg.continuous_gradient (by norm_num)
  have hHc : Continuous (fderiv ℝ (gradient g)) :=
    (hg.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  unfold steinFactorDeriv
  fun_prop

/-- The Stein factor of a `C²` function whose gradient and Hessian grow at most polynomially is
differentiable, with derivative the integral of `steinFactorDeriv`. -/
private lemma hasFDerivAt_gaussianSteinFactor (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) (x₀ : E) :
    HasFDerivAt (gaussianSteinFactor g) (∫ p, steinFactorDeriv g x₀ p
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) x₀ := by
  rw [funext (gaussianSteinFactor_eq_integral_prod hG)]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    (.of_forall fun x ↦ (integrable_steinFactor_integrand hG x).aestronglyMeasurable)
    (integrable_steinFactor_integrand hG x₀)
    ((continuous_steinFactorDeriv hg).comp (Continuous.prodMk_right x₀)).aestronglyMeasurable
    (ae_norm_steinFactorDeriv_le hG hH x₀) (integrable_steinFactorDeriv_bound k _)
    (.of_forall fun p x _ ↦ hasFDerivAt_steinFactor_integrand hg p x)

private lemma continuous_integral_steinFactorDeriv (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) :
    Continuous fun x ↦ ∫ p, steinFactorDeriv g x p
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ continuousAt_of_dominated
    (.of_forall fun x ↦
      ((continuous_steinFactorDeriv hg).comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ?_ (integrable_steinFactorDeriv_bound k (2 * K ^ 2 * (2 + ‖x₀‖) ^ (2 * k)))
    (.of_forall fun p ↦ ((continuous_steinFactorDeriv hg).comp
      (Continuous.prodMk_left p)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  filter_upwards [ae_norm_steinFactorDeriv_le hG hH x₀] with p hp
  exact hp x hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- A polynomial bound on the second derivative gives polynomial bounds, with a common constant
and exponent, on the gradient and on its derivative. -/
private lemma exists_norm_gradient_le (hg : ContDiff ℝ 2 g) {C : ℝ} {m : ℕ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ∃ (K : ℝ) (k : ℕ), (∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k) ∧
      ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨‖fderiv ℝ g 0‖ + C, m + 1, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [norm_gradient_eq_norm_fderiv]
    exact hd.norm_fderiv_le_mul_one_add_norm_pow_succ hC z
  · rw [norm_fderiv_gradient]
    refine (hC z).trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _))
      (pow_le_pow_right₀ (by simp) (by omega)) (by positivity) (by positivity))

private lemma contDiff_gaussianSteinFactor_of_le (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) :
    ContDiff ℝ 1 (gaussianSteinFactor g) :=
  contDiff_one_iff_hasFDerivAt.2 ⟨_, continuous_integral_steinFactorDeriv hg hG hH,
    hasFDerivAt_gaussianSteinFactor hg hG hH⟩

/-- **Regularity of the Stein factor.** The Stein factor of a `C²` function whose second
derivative grows at most polynomially is `C¹`. -/
theorem contDiff_gaussianSteinFactor (hg : ContDiff ℝ 2 g)
    (hg2 : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ContDiff ℝ 1 (gaussianSteinFactor g) := by
  obtain ⟨C, m, hC⟩ := hg2
  obtain ⟨K, k, hG, hH⟩ := exists_norm_gradient_le hg hC
  exact contDiff_gaussianSteinFactor_of_le hg hG hH

/-- The derivative of the Stein factor grows at most polynomially. -/
private lemma norm_fderiv_gaussianSteinFactor_le_mul (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) (x : E) :
    ‖fderiv ℝ (gaussianSteinFactor g) x‖ ≤ 2 * K ^ 2 * (∫ p : ℝ × E, exp (-p.1) *
      (1 + ‖p.2‖) ^ k ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)) *
        (1 + ‖x‖) ^ (2 * k) := by
  rw [(hasFDerivAt_gaussianSteinFactor hg hG hH x).fderiv]
  refine (norm_integral_le_of_norm_le
    (integrable_steinFactorDeriv_bound k (2 * K ^ 2 * (1 + ‖x‖) ^ (2 * k))) ?_).trans_eq ?_
  · filter_upwards [ae_pos_fst] with p hp
    exact (norm_steinFactorDeriv_le_mul hG hH x hp.le).trans_eq (by ring)
  · rw [integral_const_mul]
    ring

/-- **The gradient of the Stein factor**, bounded through Mehler averages:
`‖∇T_g(x)‖ ≤ ‖∇²g(x)‖ ∫₀^∞ e^{-t} E‖∇g(Z_t)‖ dt + ‖∇g(x)‖ ∫₀^∞ e^{-2t} E‖∇²g(Z_t)‖ dt`, with
`Z_t = e^{-t} x + √(1 - e^{-2t}) Y`. -/
private lemma norm_fderiv_gaussianSteinFactor_le (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) (x : E) :
    ‖fderiv ℝ (gaussianSteinFactor g) x‖ ≤
      ‖fderiv ℝ (gradient g) x‖ * mehlerAvg (fun t ↦ exp (-t)) (fun z ↦ ‖gradient g z‖) x +
        ‖gradient g x‖ * mehlerAvg (fun t ↦ exp (-t) * exp (-t))
          (fun z ↦ ‖fderiv ℝ (gradient g) z‖) x := by
  have i1 := integrable_mehlerAvg_integrand (w := fun t ↦ exp (-t))
    (f := fun z ↦ ‖gradient g z‖) (by fun_prop) (fun t ↦ (exp_pos _).le) (fun _ _ ↦ le_rfl)
    (by fun_prop) (fun z ↦ by rw [abs_norm]; exact hG z) x
  have i2 := integrable_mehlerAvg_integrand (w := fun t ↦ exp (-t) * exp (-t))
    (f := fun z ↦ ‖fderiv ℝ (gradient g) z‖) (by fun_prop)
    (fun t ↦ (mul_pos (exp_pos _) (exp_pos _)).le)
    (fun t ht ↦ mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.2 (by linarith)))
    (measurable_fderiv ℝ (gradient g)).norm (fun z ↦ by rw [abs_norm]; exact hH z) x
  rw [(hasFDerivAt_gaussianSteinFactor hg hG hH x).fderiv, mehlerAvg, mehlerAvg,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (i2.const_mul _)]
  exact norm_integral_le_of_norm_le ((i1.const_mul _).add (i2.const_mul _))
    (.of_forall fun p ↦ (norm_steinFactorDeriv_le x p).trans_eq (by ring))

end Derivative

section SecondOrder

variable {g : E → ℝ}

/-- The gradient of the Stein factor in `L²`, through the Mehler averages of
`norm_fderiv_gaussianSteinFactor_le`: with `a = ‖∇²g‖`, `b = ‖∇g‖` and `P`, `Q` those averages,
`E‖∇T_g(Z)‖² ≤ (3/2) E[a² P²] + 3 E[b² Q²]`, all terms being finite. -/
private lemma integral_norm_fderiv_gaussianSteinFactor_sq_le_aux (hg : ContDiff ℝ 2 g)
    {K : ℝ} {k : ℕ} (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) :
    ∫ x, ‖fderiv ℝ (gaussianSteinFactor g) x‖ ^ 2 ∂stdGaussian E ≤
      3 / 2 * ∫ x, ‖fderiv ℝ (gradient g) x‖ ^ 2 *
          mehlerAvg (fun t ↦ exp (-t)) (fun z ↦ ‖gradient g z‖) x ^ 2 ∂stdGaussian E +
        3 * ∫ x, ‖gradient g x‖ ^ 2 * mehlerAvg (fun t ↦ exp (-t) * exp (-t))
          (fun z ↦ ‖fderiv ℝ (gradient g) z‖) x ^ 2 ∂stdGaussian E := by
  have hgc : Continuous (gradient g) := hg.continuous_gradient (by norm_num)
  have hHc : Continuous (fderiv ℝ (gradient g)) :=
    (hg.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have haK (x : E) : |‖fderiv ℝ (gradient g) x‖| ≤ K * (1 + ‖x‖) ^ k := by
    rw [abs_norm]; exact hH x
  have hbK (x : E) : |‖gradient g x‖| ≤ K * (1 + ‖x‖) ^ k := by rw [abs_norm]; exact hG x
  have iaP := IsGaussian.integrable_pow_mul_pow_of_norm_le (μ := stdGaussian E)
    hHc.norm.aestronglyMeasurable
    (stronglyMeasurable_mehlerAvg (w := fun t ↦ exp (-t)) (by fun_prop)
      hgc.norm.measurable).aestronglyMeasurable haK
    (abs_mehlerAvg_le (fun t ↦ (exp_pos _).le) (fun _ _ ↦ le_rfl) hbK) 2 2
  have ibQ := IsGaussian.integrable_pow_mul_pow_of_norm_le (μ := stdGaussian E)
    hgc.norm.aestronglyMeasurable
    (stronglyMeasurable_mehlerAvg (w := fun t ↦ exp (-t) * exp (-t)) (by fun_prop)
      hHc.norm.measurable).aestronglyMeasurable hbK
    (abs_mehlerAvg_le (fun t ↦ (mul_pos (exp_pos _) (exp_pos _)).le)
      (fun t ht ↦ mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.2 (by linarith))) haK)
    2 2
  have iT : Integrable (fun x ↦ ‖fderiv ℝ (gaussianSteinFactor g) x‖ ^ 2) (stdGaussian E) := by
    simpa using IsGaussian.integrable_pow_mul_pow_of_norm_le (μ := stdGaussian E)
      (v := fun _ ↦ (1 : ℝ)) (B := 1)
      ((contDiff_gaussianSteinFactor_of_le hg hG hH).continuous_fderiv
        one_ne_zero).norm.aestronglyMeasurable
      aestronglyMeasurable_const (fun x ↦ by
        rw [norm_norm]; exact norm_fderiv_gaussianSteinFactor_le_mul hg hG hH x)
      (fun x ↦ by simpa using one_le_pow₀ (by simp : (1 : ℝ) ≤ 1 + ‖x‖)) 2 0
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iaP.const_mul _)
    (ibQ.const_mul _)]
  refine integral_mono iT ((iaP.const_mul _).add (ibQ.const_mul _)) fun x ↦ ?_
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_gaussianSteinFactor_le hg hG hH x) 2
  nlinarith [sq_nonneg (‖fderiv ℝ (gradient g) x‖ *
    mehlerAvg (fun t ↦ exp (-t)) (fun z ↦ ‖gradient g z‖) x - 2 * (‖gradient g x‖ *
      mehlerAvg (fun t ↦ exp (-t) * exp (-t)) (fun z ↦ ‖fderiv ℝ (gradient g) z‖) x))]

/-- The fourth moments of the two Mehler averages bounding `‖∇T_g‖`, whose weights have total
mass `1` and `1/2`: `E P⁴ ≤ E‖∇g‖⁴` and `√E Q⁴ ≤ (1/4) √E‖∇²g‖⁴`. -/
private lemma mehlerAvg_gradient_moments (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) :
    Integrable (fun x ↦ mehlerAvg (fun t ↦ exp (-t)) (fun z ↦ ‖gradient g z‖) x ^ 4)
        (stdGaussian E) ∧
      ∫ x, mehlerAvg (fun t ↦ exp (-t)) (fun z ↦ ‖gradient g z‖) x ^ 4 ∂stdGaussian E ≤
        ∫ x, ‖gradient g x‖ ^ 4 ∂stdGaussian E ∧
      Integrable (fun x ↦ mehlerAvg (fun t ↦ exp (-t) * exp (-t))
        (fun z ↦ ‖fderiv ℝ (gradient g) z‖) x ^ 4) (stdGaussian E) ∧
      √(∫ x, mehlerAvg (fun t ↦ exp (-t) * exp (-t))
        (fun z ↦ ‖fderiv ℝ (gradient g) z‖) x ^ 4 ∂stdGaussian E) ≤
        1 / 4 * √(∫ x, ‖fderiv ℝ (gradient g) x‖ ^ 4 ∂stdGaussian E) := by
  have hgc : Continuous (gradient g) := hg.continuous_gradient (by norm_num)
  have hHc : Continuous (fderiv ℝ (gradient g)) :=
    (hg.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨iP4, hP4⟩ := integral_mehlerAvg_pow_four_le (w := fun t ↦ exp (-t)) (by fun_prop)
    (fun t ↦ (exp_pos _).le) (fun _ _ ↦ le_rfl) hgc.norm.measurable (fun _ ↦ norm_nonneg _)
    (fun x ↦ by rw [abs_norm]; exact hG x)
  obtain ⟨iQ4, hQ4⟩ := integral_mehlerAvg_pow_four_le (w := fun t ↦ exp (-t) * exp (-t))
    (by fun_prop) (fun t ↦ (mul_pos (exp_pos _) (exp_pos _)).le)
    (fun t ht ↦ mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.2 (by linarith)))
    hHc.norm.measurable (fun _ ↦ norm_nonneg _) (fun x ↦ by rw [abs_norm]; exact hH x)
  have hint₂ : ∫ t in Ioi 0, exp (-t) * exp (-t) = 1 / 2 := by
    simp_rw [← exp_add, show ∀ t : ℝ, -t + -t = -2 * t from fun t ↦ by ring]
    rw [integral_exp_mul_Ioi (by norm_num) 0]
    norm_num
  rw [integral_exp_neg_Ioi_zero, one_pow, one_mul] at hP4
  rw [hint₂] at hQ4
  refine ⟨iP4, hP4, iQ4, (Real.sqrt_le_sqrt hQ4).trans_eq ?_⟩
  rw [Real.sqrt_mul (by norm_num), show ((1 : ℝ) / 2) ^ 4 = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **The gradient of the Stein factor in `L²`.** For a `C²` function `g` whose second derivative
grows at most polynomially, `E‖∇T_g(Z)‖² ≤ (9/4) √E‖∇²g(Z)‖⁴ √E‖∇g(Z)‖⁴` for a standard Gaussian
vector `Z`. -/
theorem integral_norm_fderiv_gaussianSteinFactor_sq_le (hg : ContDiff ℝ 2 g)
    (hg2 : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ∫ x, ‖fderiv ℝ (gaussianSteinFactor g) x‖ ^ 2 ∂stdGaussian E ≤
      9 / 4 * √(∫ x, ‖iteratedFDeriv ℝ 2 g x‖ ^ 4 ∂stdGaussian E) *
        √(∫ x, ‖fderiv ℝ g x‖ ^ 4 ∂stdGaussian E) := by
  obtain ⟨C, m, hC⟩ := hg2
  obtain ⟨K, k, hG, hH⟩ := exists_norm_gradient_le hg hC
  have hgc : Continuous (gradient g) := hg.continuous_gradient (by norm_num)
  have hHc : Continuous (fderiv ℝ (gradient g)) :=
    (hg.gradient_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have haK (x : E) : |‖fderiv ℝ (gradient g) x‖| ≤ K * (1 + ‖x‖) ^ k := by
    rw [abs_norm]; exact hH x
  have hbK (x : E) : |‖gradient g x‖| ≤ K * (1 + ‖x‖) ^ k := by rw [abs_norm]; exact hG x
  have ia4 : Integrable (fun x ↦ ‖fderiv ℝ (gradient g) x‖ ^ 4) (stdGaussian E) := by
    simpa using IsGaussian.integrable_pow_mul_pow_of_norm_le (μ := stdGaussian E)
      hHc.norm.aestronglyMeasurable
      hHc.norm.aestronglyMeasurable haK haK 4 0
  have ib4 : Integrable (fun x ↦ ‖gradient g x‖ ^ 4) (stdGaussian E) := by
    simpa using IsGaussian.integrable_pow_mul_pow_of_norm_le (μ := stdGaussian E)
      hgc.norm.aestronglyMeasurable
      hgc.norm.aestronglyMeasurable hbK hbK 4 0
  obtain ⟨iP4, hP4, iQ4, hsQ⟩ := mehlerAvg_gradient_moments hg hG hH
  have ha4 : ∫ x, ‖fderiv ℝ (gradient g) x‖ ^ 4 ∂stdGaussian E =
      ∫ x, ‖iteratedFDeriv ℝ 2 g x‖ ^ 4 ∂stdGaussian E := by simp only [norm_fderiv_gradient]
  have hb4 : ∫ x, ‖gradient g x‖ ^ 4 ∂stdGaussian E =
      ∫ x, ‖fderiv ℝ g x‖ ^ 4 ∂stdGaussian E := by simp only [norm_gradient_eq_norm_fderiv]
  -- The Cauchy–Schwarz inequality `E[u² v²] ≤ √E[u⁴] √E[v⁴]`.
  have hcs {u v : E → ℝ} (hu : AEStronglyMeasurable u (stdGaussian E))
      (hv : AEStronglyMeasurable v (stdGaussian E))
      (hu4 : Integrable (fun x ↦ u x ^ 4) (stdGaussian E))
      (hv4 : Integrable (fun x ↦ v x ^ 4) (stdGaussian E)) :
      ∫ x, u x ^ 2 * v x ^ 2 ∂stdGaussian E ≤
        √(∫ x, u x ^ 4 ∂stdGaussian E) * √(∫ x, v x ^ 4 ∂stdGaussian E) := by
    have h := sq_integral_mul_le_integral_sq_mul_integral_sq
      ((memLp_two_iff_integrable_sq (f := fun x ↦ u x ^ 2) (by fun_prop)).2
        (by simpa only [← pow_mul] using hu4))
      ((memLp_two_iff_integrable_sq (f := fun x ↦ v x ^ 2) (by fun_prop)).2
        (by simpa only [← pow_mul] using hv4))
    simp only [← pow_mul] at h
    rw [← Real.sqrt_mul (integral_nonneg fun x ↦ by positivity)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  refine (integral_norm_fderiv_gaussianSteinFactor_sq_le_aux hg hG hH).trans ?_
  rw [← ha4, ← hb4]
  calc _ ≤ 3 / 2 * (√(∫ x, ‖fderiv ℝ (gradient g) x‖ ^ 4 ∂stdGaussian E) *
          √(∫ x, ‖gradient g x‖ ^ 4 ∂stdGaussian E)) +
        3 * (√(∫ x, ‖gradient g x‖ ^ 4 ∂stdGaussian E) *
          (1 / 4 * √(∫ x, ‖fderiv ℝ (gradient g) x‖ ^ 4 ∂stdGaussian E))) := by
        gcongr
        · exact (hcs hHc.norm.aestronglyMeasurable
            (stronglyMeasurable_mehlerAvg (by fun_prop)
              hgc.norm.measurable).aestronglyMeasurable ia4 iP4).trans (by gcongr)
        · exact (hcs hgc.norm.aestronglyMeasurable
            (stronglyMeasurable_mehlerAvg (by fun_prop)
              hHc.norm.measurable).aestronglyMeasurable ib4 iQ4).trans (by gcongr)
    _ = _ := by ring

/-- The Stein factor is square integrable, since it is `C¹` with polynomially growing
derivative. -/
private lemma integrable_sub_gaussianSteinFactor_sq (hg : ContDiff ℝ 2 g) {K : ℝ} {k : ℕ}
    (hG : ∀ z, ‖gradient g z‖ ≤ K * (1 + ‖z‖) ^ k)
    (hH : ∀ z, ‖fderiv ℝ (gradient g) z‖ ≤ K * (1 + ‖z‖) ^ k) (v : ℝ) :
    Integrable (fun x ↦ (v - gaussianSteinFactor g x) ^ 2) (stdGaussian E) := by
  have hT := contDiff_gaussianSteinFactor_of_le hg hG hH
  set D := 2 * K ^ 2 * ∫ p : ℝ × E, exp (-p.1) * (1 + ‖p.2‖) ^ k
    ∂(volume.restrict (Ioi (0 : ℝ))).prod (stdGaussian E)
  refine IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
    ((continuous_const.sub hT.continuous).pow 2).aestronglyMeasurable
    (C := (|v| + (‖gaussianSteinFactor g 0‖ + D)) ^ 2) (m := (2 * k + 1) * 2) fun x ↦ ?_
  have h := (hT.differentiable one_ne_zero).norm_le_mul_one_add_norm_pow_succ
    (norm_fderiv_gaussianSteinFactor_le_mul hg hG hH) x
  have h1 : 1 ≤ (1 + ‖x‖) ^ (2 * k + 1) := one_le_pow₀ (by simp)
  rw [norm_pow, Real.norm_eq_abs, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  rw [← Real.norm_eq_abs (gaussianSteinFactor g x)]
  nlinarith [abs_nonneg v]

/-- **The distance of the Stein factor from the variance.** For a centred `C²` function `g` whose
second derivative grows at most polynomially and `v = E g(Z)²`,
`E|v - T_g(Z)| ≤ (3/2) (E‖∇²g(Z)‖⁴)^{1/4} (E‖∇g(Z)‖⁴)^{1/4}` for a standard Gaussian vector `Z`. -/
theorem integral_abs_sub_gaussianSteinFactor_le (hg : ContDiff ℝ 2 g)
    (hg2 : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) :
    ∫ x, |(∫ y, g y ^ 2 ∂stdGaussian E) - gaussianSteinFactor g x| ∂stdGaussian E ≤
      3 / 2 * (∫ x, ‖iteratedFDeriv ℝ 2 g x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) *
        (∫ x, ‖fderiv ℝ g x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, m, hC⟩ := hg2
  obtain ⟨K, k, hG, hH⟩ := exists_norm_gradient_le hg hC
  set v := ∫ y, g y ^ 2 ∂stdGaussian E
  set α := ∫ x, ‖iteratedFDeriv ℝ 2 g x‖ ^ 4 ∂stdGaussian E
  set β := ∫ x, ‖fderiv ℝ g x‖ ^ 4 ∂stdGaussian E
  have hα : 0 ≤ α := integral_nonneg fun _ ↦ by positivity
  have hβ : 0 ≤ β := integral_nonneg fun _ ↦ by positivity
  have hT := contDiff_gaussianSteinFactor hg ⟨C, m, hC⟩
  -- `E T_g(Z) = v` by the covariance representation with `φ = id`.
  have hmean : ∫ x, gaussianSteinFactor g x ∂stdGaussian E = v :=
    integral_gaussianSteinFactor_eq_integral_sq (hg.of_le (by norm_num))
      ⟨K, k, fun x ↦ (norm_gradient_eq_norm_fderiv g x).symm.trans_le (hG x)⟩ hg0
  -- `E|v - T_g| ≤ √E(v - T_g)²`.
  have hJ : ∫ x, |v - gaussianSteinFactor g x| ∂stdGaussian E ≤
      √(∫ x, (v - gaussianSteinFactor g x) ^ 2 ∂stdGaussian E) := by
    have h := Integrable.abs_integral_le_sqrt_integral_sq
      (g := fun x ↦ |v - gaussianSteinFactor g x|)
      (by simpa only [sq_abs] using integrable_sub_gaussianSteinFactor_sq hg hG hH v) (by simp)
    simp only [sq_abs] at h
    exact (le_abs_self _).trans h
  -- The Poincaré inequality for `T_g` and the bound on its gradient.
  have hvar : ∫ x, (v - gaussianSteinFactor g x) ^ 2 ∂stdGaussian E ≤ 9 / 4 * √α * √β := by
    have h := hT.variance_le_integral_norm_fderiv_sq_stdGaussian
      ⟨_, _, norm_fderiv_gaussianSteinFactor_le_mul hg hG hH⟩
    rw [variance_eq_integral hT.continuous.aemeasurable, hmean] at h
    simp_rw [← neg_sub v, neg_sq] at h
    exact h.trans (integral_norm_fderiv_gaussianSteinFactor_sq_le hg ⟨C, m, hC⟩)
  calc _ ≤ √(9 / 4 * √α * √β) := hJ.trans (Real.sqrt_le_sqrt hvar)
    _ = 3 / 2 * α ^ (1 / 4 : ℝ) * β ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hα, ← Real.rpow_mul hβ]
        norm_num

end SecondOrder

end TauCeti.Probability
