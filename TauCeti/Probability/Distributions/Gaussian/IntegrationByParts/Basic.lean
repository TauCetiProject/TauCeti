/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.CenteredMoment
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian integration by parts

This file proves Gaussian integration by parts for any mean and variance, for test functions with
values in a Banach space. For a differentiable test function, it assumes only that the derivative
and the centered first moment are integrable; integrability of the function itself follows.
Real-valued and standard-normal forms are recorded as corollaries, as is a parametric form that
integrates the identity against an s-finite measure in an auxiliary variable.
It also records the identity for affine test functions, and the first moments about the mean over
half-lines, which are the identity for the indicator functions of half-lines.
For continuously differentiable functions `Φ` (bounded, with bounded derivative) and `g` (with
bounded derivative), it also proves a Gaussian integration-by-parts identity under a
trigonometric rotation.
-/

public section

open MeasureTheory ProbabilityTheory
open Real
open scoped NNReal

namespace TauCeti.Probability

/-- **Gaussian integration by parts** for vector-valued test functions. For a differentiable
function whose derivative and centered first moment are integrable under `gaussianReal μ v`, its
centered first moment is `v` times the expectation of its derivative. At zero variance both sides
vanish. -/
theorem integral_sub_smul_eq_smul_integral_deriv_gaussianReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : ℝ) (v : ℝ≥0) (f : ℝ → E)
    (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x => (x - μ) • f x) (gaussianReal μ v))
    (hdf : Integrable (deriv f) (gaussianReal μ v)) :
    ∫ x, (x - μ) • f x ∂(gaussianReal μ v) =
      (v : ℝ) • ∫ x, deriv f x ∂(gaussianReal μ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hm : StronglyMeasurable (fun x : ℝ => (x - μ) • f x) :=
      ((continuous_id.sub continuous_const).smul hf.continuous).stronglyMeasurable
    rw [gaussianReal_zero_var, integral_dirac' _ _ hm]
    simp
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hfi := hf.continuous.integrable_of_integrable_sub_smul hxf
  let p : ℝ → ℝ := gaussianPDFReal μ v
  have hfp : Integrable (fun x => (-(x - μ) / (v : ℝ) * p x) • f x) volume := by
    have h := Integrable.smul (-(v : ℝ)⁻¹)
      ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1 hxf)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    ring
  have hparts : ∫ x, p x • deriv f x = -∫ x, (-(x - μ) / (v : ℝ) * p x) • f x := by
    have h := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (u := p) (v := f)
      (u' := fun x => -(x - μ) / (v : ℝ) * p x) (v' := deriv f)
      (fun x _ => hasDerivAt_gaussianPDFReal μ v x) (fun x _ => (hf x).hasDerivAt)
      (by simpa only [ContinuousLinearMap.lsmul_apply] using
        (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1 hdf)
      (by simpa only [ContinuousLinearMap.lsmul_apply] using hfp)
      (by simpa only [ContinuousLinearMap.lsmul_apply] using
        (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1 hfi)
    simpa only [ContinuousLinearMap.lsmul_apply] using h
  have hgauss (g : ℝ → E) : ∫ x, g x ∂(gaussianReal μ v) = ∫ x, p x • g x :=
    integral_gaussianReal_eq_integral_smul hv
  have hkernel (x : ℝ) :
      p x • (x - μ) • f x = (-(v : ℝ)) • ((-(x - μ) / (v : ℝ) * p x) • f x) := by
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  calc
    ∫ x, (x - μ) • f x ∂(gaussianReal μ v) = ∫ x, p x • (x - μ) • f x := hgauss _
    _ = ∫ x, (-(v : ℝ)) • ((-(x - μ) / (v : ℝ) * p x) • f x) :=
      integral_congr_ae (ae_of_all _ hkernel)
    _ = (-(v : ℝ)) • ∫ x, (-(x - μ) / (v : ℝ) * p x) • f x := integral_smul _ _
    _ = (v : ℝ) • ∫ x, p x • deriv f x := by rw [hparts, smul_neg, neg_smul]
    _ = (v : ℝ) • ∫ x, deriv f x ∂(gaussianReal μ v) := by rw [hgauss (deriv f)]

/-- The first moment of `N(m, v)` about its mean over a right half-line:
`∫ x in Ioi t, (x - m) ∂N(m, v) = v φ(t)`, with `φ` the density. This is Gaussian integration by
parts for the indicator function of the half-line. At zero variance both sides vanish. -/
theorem setIntegral_Ioi_sub_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x in Set.Ioi t, (x - m) ∂gaussianReal m v = v * gaussianPDFReal m v t := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, ← integral_indicator measurableSet_Ioi, integral_dirac]
    simp [Set.indicator_apply]
  have hint : Integrable (fun x ↦ x - m) (gaussianReal m v) :=
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).sub (integrable_const m)
  rw [setIntegral_gaussianReal_eq_setIntegral_smul hv measurableSet_Ioi]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ -(v * gaussianPDFReal m v x))
      (gaussianPDFReal m v x • (x - m)) x := by
    convert ((hasDerivAt_gaussianPDFReal m v x).const_mul (v : ℝ)).neg using 1
    rw [smul_eq_mul]
    field_simp
  have hlim : Filter.Tendsto (fun x ↦ -(v * gaussianPDFReal m v x)) Filter.atTop (nhds 0) := by
    simpa using (((tendsto_gaussianPDFReal_cocompact m v).mono_left
      atTop_le_cocompact).const_mul (v : ℝ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
    ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1 hint).integrableOn hlim]
  ring

/-- The first moment of `N(m, v)` about its mean over a left half-line:
`∫ x in Iic t, (x - m) ∂N(m, v) = -v φ(t)`, with `φ` the density. At zero variance both sides
vanish. -/
theorem setIntegral_Iic_sub_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x in Set.Iic t, (x - m) ∂gaussianReal m v = -(v * gaussianPDFReal m v t) := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hint := hid.sub (integrable_const m)
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := t) hint.integrableOn hint.integrableOn
  simp only [Pi.sub_apply] at hsum
  rw [setIntegral_Ioi_sub_gaussianReal, integral_sub hid (integrable_const m),
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self] at hsum
  linarith

/-- **Gaussian integration by parts with a parameter.** For a family of differentiable test
functions `g y`, Gaussian integration by parts in the second variable holds after integrating
against an s-finite measure `ν` in the first variable, provided both integrands are integrable for
the product measure `ν.prod (gaussianReal a v)`. -/
theorem integral_prod_gaussianReal_sub_smul_eq_smul_integral_deriv {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : Measure α} [SFinite ν] (a : ℝ) (v : ℝ≥0) (g : α → ℝ → E)
    (hg : ∀ y, Differentiable ℝ (g y))
    (h₁ : Integrable (fun p ↦ (p.2 - a) • g p.1 p.2) (ν.prod (gaussianReal a v)))
    (h₂ : Integrable (fun p ↦ deriv (g p.1) p.2) (ν.prod (gaussianReal a v))) :
    ∫ p, (p.2 - a) • g p.1 p.2 ∂(ν.prod (gaussianReal a v)) =
      (v : ℝ) • ∫ p, deriv (g p.1) p.2 ∂(ν.prod (gaussianReal a v)) := by
  rw [integral_prod _ h₁, integral_prod _ h₂, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [h₁.prod_right_ae, h₂.prod_right_ae] with y hy₁ hy₂
  exact integral_sub_smul_eq_smul_integral_deriv_gaussianReal a v (g y) (hg y) hy₁ hy₂

/-- **Gaussian integration by parts** for real test functions. -/
theorem integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    (μ : ℝ) (v : ℝ≥0) (f : ℝ → ℝ)
    (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x => (x - μ) * f x) (gaussianReal μ v))
    (hdf : Integrable (deriv f) (gaussianReal μ v)) :
    ∫ x, (x - μ) * f x ∂(gaussianReal μ v) =
      (v : ℝ) * ∫ x, deriv f x ∂(gaussianReal μ v) :=
  integral_sub_smul_eq_smul_integral_deriv_gaussianReal μ v f hf hxf hdf

/-- For the standard Gaussian, a differentiable test function satisfies Stein's identity whenever
its derivative and `x * f x` are integrable. -/
theorem integral_mul_eq_integral_deriv_gaussianReal (f : ℝ → ℝ)
    (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hdf : Integrable (deriv f) (gaussianReal 0 1)) :
    ∫ x, x * f x ∂(gaussianReal 0 1) =
      ∫ x, deriv f x ∂(gaussianReal 0 1) := by
  have hxf' : Integrable (fun x => (x - 0) * f x) (gaussianReal 0 1) := by
    simpa using hxf
  simpa using
    (integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      (μ := 0) (v := 1) f hf hxf' hdf)

/-- Gaussian integration by parts for `x * f (a + s * x)` under the standard law. -/
theorem integral_mul_comp_affine_gaussianReal {f : ℝ → ℝ} {A B : ℝ}
    (hf : ContDiff ℝ 1 f) (hA : ∀ x, |f x| ≤ A)
    (hB : ∀ x, |deriv f x| ≤ B) (a s : ℝ) :
    ∫ v, v * f (a + s * v) ∂(gaussianReal 0 1) =
      s * ∫ v, deriv f (a + s * v) ∂(gaussianReal 0 1) := by
  have hc : Continuous f := hf.continuous
  have hd : ∀ v, HasDerivAt (fun v => f (a + s * v)) (deriv f (a + s * v) * s) v := fun v => by
    have h1 : HasDerivAt (fun v : ℝ => a + s * v) s v := by
      simpa using ((hasDerivAt_id v).const_mul s).const_add a
    exact (hf.differentiable one_ne_zero (a + s * v)).hasDerivAt.comp v h1
  have hder : deriv (fun v => f (a + s * v)) = fun v => deriv f (a + s * v) * s :=
    funext fun v => (hd v).deriv
  have key := integral_mul_eq_integral_deriv_gaussianReal (fun v => f (a + s * v))
    (fun v => (hd v).differentiableAt)
    (by
      refine ((integrable_abs_gaussianReal 0 1).const_mul A).mono'
        (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    (by
      rw [hder]
      refine (integrable_const (B * |s|)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _))
  rw [key, hder]
  simp_rw [mul_comm (deriv f _) s]
  exact integral_const_mul s _

private theorem integral_gaussian_reflection_rot (θ : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hF : Continuous fun p : ℝ × ℝ =>
      F (cos θ * p.1 + sin θ * p.2) p.1 (-p.2)) :
    (∫ p, F p.1 (cos θ * p.1 + sin θ * p.2) (-sin θ * p.1 + cos θ * p.2)
      ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1))) =
    ∫ p, F (cos θ * p.1 + sin θ * p.2) p.1 (-p.2)
      ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  have hchange := (measurePreserving_reflection_gaussianReal θ).hasLaw.integral_comp
    hF.aestronglyMeasurable
  have hrot (p : ℝ × ℝ) :
      cos θ * (cos θ * p.1 + sin θ * p.2) +
        sin θ * (sin θ * p.1 - cos θ * p.2) = p.1 := by
    linear_combination p.1 * (cos_sq_add_sin_sq θ)
  convert hchange using 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.comp_def, hrot]
  congr 1
  ring

private theorem integrable_rot_first_moment {Φ g : ℝ → ℝ} {A L : ℝ}
    (hΦ : Continuous Φ) (hg : Continuous g) (hΦb : ∀ x, |Φ x| ≤ A)
    (hgb : ∀ x, |g x| ≤ L) (c s : ℝ) :
    Integrable (fun q : ℝ × ℝ => -(g q.1 * (q.2 * Φ (c * q.1 + s * q.2))))
      (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hΦb 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hgb 0)
  refine ((integrable_abs_add_abs_gaussianReal 0 0 1 1).const_mul (A * L)).mono'
    (by fun_prop) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  simp only [abs_neg, abs_mul]
  calc
    |g q.1| * (|q.2| * |Φ (c * q.1 + s * q.2)|) ≤ L * (|q.2| * A) := by
      gcongr <;> first | exact hgb _ | exact hΦb _
    _ = A * L * |q.2| := by ring
    _ ≤ A * L * (|q.1| + |q.2|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (mul_nonneg hA0 hL0)

/-- For independent standard Gaussians `X` and `Y`, bounded continuously differentiable `Φ` with
bounded derivative, and continuously differentiable `g` with bounded derivative, Gaussian
integration by parts gives
`E[Φ(X) g'(cos θ * X + sin θ * Y) (-sin θ * X + cos θ * Y)] =
  -sin θ * E[Φ'(X) g'(cos θ * X + sin θ * Y)]`. -/
theorem integral_mul_deriv_rot_gaussianReal {Φ g : ℝ → ℝ} {A B L : ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦb : ∀ x, |Φ x| ≤ A)
    (hΦdb : ∀ x, |deriv Φ x| ≤ B) (hg : ContDiff ℝ 1 g)
    (hdg : ∀ x, |deriv g x| ≤ L) (θ : ℝ) :
    ∫ p, Φ p.1 *
      (deriv g (cos θ * p.1 + sin θ * p.2) * (-sin θ * p.1 + cos θ * p.2))
        ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) =
      -sin θ * ∫ p, deriv Φ p.1 * deriv g (cos θ * p.1 + sin θ * p.2)
        ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
  set c := cos θ
  set s := sin θ
  let H : ℝ × ℝ → ℝ := fun q =>
    -(deriv g q.1 * (q.2 * Φ (c * q.1 + s * q.2)))
  have hHint : Integrable H (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
    exact integrable_rot_first_moment hΦ.continuous (by fun_prop) hΦb hdg c s
  let K : ℝ × ℝ → ℝ := fun q => deriv g q.1 * deriv Φ (c * q.1 + s * q.2)
  have hKint : Integrable K (Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hdg 0)
    refine Integrable.of_bound (by fun_prop) (L * B) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hdg _) (hΦdb _) (abs_nonneg _) hL0
  -- Integrate by parts in the second coordinate, then apply Fubini to both integrands.
  have hinner : ∀ u : ℝ, ∫ v, H (u, v) ∂(gaussianReal 0 1) =
      -s * (deriv g u * ∫ v, deriv Φ (c * u + s * v) ∂(gaussianReal 0 1)) := by
    intro u
    have hform : ∀ v : ℝ, H (u, v) = -(deriv g u) * (v * Φ (c * u + s * v)) := by
      intro v
      simp only [H]
      ring
    simp_rw [hform]
    rw [integral_const_mul,
      integral_mul_comp_affine_gaussianReal hΦ hΦb hΦdb (c * u) s]
    ring
  calc
    _ = ∫ p, H p ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
      convert integral_gaussian_reflection_rot θ
        (fun x y z ↦ Φ x * (deriv g y * z)) (by fun_prop) using 1
      apply integral_congr_ae
      filter_upwards with p
      dsimp [H]
      ring
    _ = -s * ∫ p, K p ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
      rw [integral_prod _ hHint]
      simp_rw [hinner]
      rw [integral_const_mul]
      congr 1
      rw [integral_prod _ hKint]
      simp only [K]
      exact integral_congr_ae (ae_of_all _ fun u ↦ (integral_const_mul _ _).symm)
    _ = -s * ∫ p, deriv Φ p.1 * deriv g (c * p.1 + s * p.2)
          ∂(Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)) := by
      congr 1
      convert (integral_gaussian_reflection_rot θ
        (fun x y _ ↦ deriv Φ x * deriv g y) (by fun_prop)).symm using 1
      apply integral_congr_ae
      filter_upwards with p
      dsimp [K]
      ring

end TauCeti.Probability
