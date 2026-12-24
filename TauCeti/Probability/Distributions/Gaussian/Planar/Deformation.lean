/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Gaussian mass under a planar deformation

For a measurable even profile `f` on `(-w,w)`, fill the part of its hypograph with `|t| < x` by
entire vertical lines. The quantity `(1 + γ(Aₓ))/2` for the resulting set `Aₓ` is
`Φ(x) + ∫ t in x..w, Φ(f(t)) φ(t)`, where `Φ` and `φ` denote the standard normal distribution
function and density. Its Gaussian quantile is the half-width of the centered strip with the
same mass. These integral formulas make sense without smoothness or concavity at the endpoints.

This file gives the mass bounds, the equal-mass strip radius and its derivative, and the
variation of the boundary comparison used to compare Gaussian perimeters with strips.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2, pp. 1934–1935.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TauCeti.Probability.GaussianPlanar

/-- The quantity `(1 + γ(Aₓ))/2` for the deformation that fills vertical lines over `(-x,x)`
in a measurable even hypograph of half-width `w`. The interpretation applies for `0 ≤ x ≤ w`.
The defining integral is oriented when `w < x`. -/
def halfMass (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x +
    ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t

/-- The integral formula for the deformed half-mass. -/
theorem halfMass_def (w : ℝ) (f : ℝ → ℝ) :
    halfMass w f = fun x ↦ cdf (gaussianReal 0 1) x +
      ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t := (rfl)

/-- For `0 ≤ x ≤ w` and a measurable even profile, the half-width of the centered strip
with the mass encoded by `halfMass`. -/
def stripRadius (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (halfMass w f x)

/-- The strip radius is the Gaussian quantile of the deformed half-mass. -/
theorem stripRadius_def (w : ℝ) (f : ℝ → ℝ) :
    stripRadius w f = fun x ↦ (gaussianReal 0 1).quantile (halfMass w f x) := (rfl)

/-- Filling all vertical lines gives the half-mass of the full strip. -/
@[simp] theorem halfMass_self (w : ℝ) (f : ℝ → ℝ) :
    halfMass w f w = cdf (gaussianReal 0 1) w := by
  simp [halfMass_def]

/-- The deformed half-mass lies between the half-masses of the inner and outer strips. -/
theorem halfMass_mem_Icc {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hx : x ≤ w) :
    halfMass w f x ∈ Icc (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) w) := by
  have hi := ((integrable_gaussianPDFReal 0 1).bdd_mul
    (((monotone_cdf (gaussianReal 0 1)).measurable.comp hf).aestronglyMeasurable)
    (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)).intervalIntegrable (a := x) (b := w)
  have hφ := (integrable_gaussianPDFReal 0 1).intervalIntegrable (a := x) (b := w)
  have hnonneg : 0 ≤ ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t :=
    intervalIntegral.integral_nonneg hx fun t _ ↦
      mul_nonneg (cdf_nonneg _ _) (gaussianPDFReal_nonneg _ _ _)
  have hle := intervalIntegral.integral_mono_on hx hi hφ
    (fun t _ ↦ mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) (cdf_le_one _ _))
  have heq : (∫ t in x..w, gaussianPDFReal 0 1 t) =
      cdf (gaussianReal 0 1) w - cdf (gaussianReal 0 1) x := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero t) hφ
  simp only [Function.comp_apply] at hle
  rw [halfMass_def]
  constructor <;> linarith

/-- A profile nonincreasing on `[x,w)` bounds the deformed half-mass by the mixture of the inner
and outer strip half-masses, with mixing weight `Φ(f(x))`. No condition is imposed on `f w`. -/
theorem halfMass_le_of_antitoneOn {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hx : x ≤ w)
    (hanti : AntitoneOn f (Ico x w)) :
    halfMass w f x ≤ cdf (gaussianReal 0 1) (f x) * cdf (gaussianReal 0 1) w +
      (1 - cdf (gaussianReal 0 1) (f x)) * cdf (gaussianReal 0 1) x := by
  have hi := ((integrable_gaussianPDFReal 0 1).bdd_mul
    (((monotone_cdf (gaussianReal 0 1)).measurable.comp hf).aestronglyMeasurable)
    (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)).intervalIntegrable (a := x) (b := w)
  have hφ := (integrable_gaussianPDFReal 0 1).intervalIntegrable (a := x) (b := w)
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hx hi
    (hφ.const_mul (cdf (gaussianReal 0 1) (f x))) fun t ht ↦
      mul_le_mul_of_nonneg_right ((monotone_cdf _)
        (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1.le))
        (gaussianPDFReal_nonneg _ _ _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero t) hφ] at hle
  simp only [Function.comp_apply] at hle
  rw [halfMass_def]
  linarith

/-- For `x ≤ w`, the deformed half-mass is strictly between zero and one. -/
theorem halfMass_mem_Ioo {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hx : x ≤ w) :
    halfMass w f x ∈ Ioo 0 1 :=
  ⟨(cdf_gaussianReal_pos 0 one_ne_zero x).trans_le (halfMass_mem_Icc hf hx).1,
    (halfMass_mem_Icc hf hx).2.trans_lt (cdf_gaussianReal_lt_one 0 one_ne_zero w)⟩

/-- The centered strip of radius `stripRadius` has exactly the deformed mass. -/
@[simp] theorem cdf_stripRadius {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hx : x ≤ w) :
    cdf (gaussianReal 0 1) (stripRadius w f x) = halfMass w f x := by
  rw [stripRadius_def]
  exact cdf_quantile_gaussianReal 0 one_ne_zero (halfMass_mem_Ioo hf hx)

/-- The radius of the equal-mass strip lies between the inner and outer radii. -/
theorem stripRadius_mem_Icc {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hx : x ≤ w) :
    stripRadius w f x ∈ Icc x w := by
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hb := halfMass_mem_Icc hf hx
  rw [← cdf_stripRadius hf hx] at hb
  exact ⟨hmono.le_iff_le.mp hb.1, hmono.le_iff_le.mp hb.2⟩

/-- The radius of the final strip is its original half-width. -/
@[simp] theorem stripRadius_self (w : ℝ) (f : ℝ → ℝ) : stripRadius w f w = w := by
  simp only [stripRadius_def, halfMass_self]
  exact quantile_cdf_gaussianReal 0 one_ne_zero w

/-- The deformed half-mass varies continuously even for a merely measurable profile. -/
theorem continuous_halfMass (w : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Continuous (halfMass w f) := by
  have hi := (integrable_gaussianPDFReal 0 1).bdd_mul
    (((monotone_cdf (gaussianReal 0 1)).measurable.comp hf).aestronglyMeasurable)
    (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)
  have hc : Continuous fun t : ℝ ↦ cdf (gaussianReal 0 1) t :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt
  rw [halfMass_def]
  convert hc.sub (hi.continuous_primitive w) using 1
  funext x
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [intervalIntegral.integral_symm w]
  ring

/-- The equal-mass radius is continuous at every `x ≤ w`, including the outer endpoint. -/
theorem continuousAt_stripRadius {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hx : x ≤ w) :
    ContinuousAt (stripRadius w f) x := by
  simp only [stripRadius_def]
  exact (hasDerivAt_quantile_gaussianReal 0 1 (halfMass_mem_Ioo hf hx)).continuousAt.comp
    (continuous_halfMass w hf).continuousAt

/-- The rate of increase of the deformed half-mass is the Gaussian density of the new vertical
line times the missing mass above the profile. No regularity is needed at `w`. -/
theorem hasDerivAt_halfMass {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfx : ContinuousAt f x) :
    HasDerivAt (halfMass w f)
      ((1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x) x := by
  have hc : ContinuousAt (fun t ↦ cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t) x := by
    exact ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f x)).continuousAt.comp hfx).mul
      (hasDerivAt_gaussianPDFReal 0 1 x).continuousAt
  have hi := (integrable_gaussianPDFReal 0 1).bdd_mul
    (((monotone_cdf (gaussianReal 0 1)).measurable.comp hf).aestronglyMeasurable)
    (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)
  have hm : StronglyMeasurableAtFilter
      (fun t ↦ cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t) (𝓝 x) volume :=
    (((monotone_cdf (gaussianReal 0 1)).measurable.comp hf).mul
      (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable.stronglyMeasurableAtFilter
  have hd := intervalIntegral.integral_hasDerivAt_left
    (hi.intervalIntegrable (a := x) (b := w)) hm hc
  simp only [halfMass_def]
  have h := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).add hd
  convert h using 1
  · funext t
    simp only [Pi.add_apply, Function.comp_apply]
  · simp only [Function.comp_apply]
    ring

/-- Derivative of the half-width of the strip with the deformed Gaussian mass. -/
theorem hasDerivAt_stripRadius {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfx : ContinuousAt f x) (hx : x ≤ w) :
    HasDerivAt (stripRadius w f)
      (((1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x) /
        gaussianPDFReal 0 1 (stripRadius w f x)) x := by
  simp only [stripRadius_def]
  simpa only [Function.comp_def, div_eq_mul_inv, mul_comm] using
    (hasDerivAt_quantile_gaussianReal 0 1 (halfMass_mem_Ioo hf hx)).comp x
      (hasDerivAt_halfMass hf hfx)

/-- The Gaussian boundary integral above the two unfilled intervals, divided by two.
It is the integral of the graph's Gaussian arc-length density on `(x,w)`. -/
def boundaryIntegral (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in x..w, gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
    Real.sqrt (1 + (deriv f t) ^ 2)

/-- The graph integral defining the remaining half-boundary. -/
theorem boundaryIntegral_def (w : ℝ) (f : ℝ → ℝ) :
    boundaryIntegral w f = fun x ↦ ∫ t in x..w,
      gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) * Real.sqrt (1 + (deriv f t) ^ 2) := (rfl)

/-- No curved boundary remains when all vertical lines have been filled. -/
@[simp] theorem boundaryIntegral_self (w : ℝ) (f : ℝ → ℝ) : boundaryIntegral w f w = 0 := by
  simp [boundaryIntegral_def]

/-- The boundary comparison along the deformation, normalized by `2π`.
The first term is the remaining graph contribution, the second is the moving vertical
boundary contribution, and the last is the radius-weighted perimeter of the equal-mass strip. -/
def perimeterGap (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  w * boundaryIntegral w f x +
    x * (1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x -
    stripRadius w f x * gaussianPDFReal 0 1 (stripRadius w f x)

/-- The boundary comparison in terms of its three contributions. -/
theorem perimeterGap_def (w : ℝ) (f : ℝ → ℝ) :
    perimeterGap w f = fun x ↦ w * boundaryIntegral w f x +
      x * (1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x -
      stripRadius w f x * gaussianPDFReal 0 1 (stripRadius w f x) := (rfl)

/-- Differentiating the unfilled boundary removes its Gaussian arc-length density at `x`.
The integral may be improper at the fixed endpoint `w`. -/
theorem hasDerivAt_boundaryIntegral {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfx : ContinuousAt f x) (hdfx : ContinuousAt (deriv f) x)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume x w) :
    HasDerivAt (boundaryIntegral w f)
      (-(gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
        Real.sqrt (1 + (deriv f x) ^ 2))) x := by
  have hc : ContinuousAt (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) x :=
    ((hasDerivAt_gaussianPDFReal 0 1 x).continuousAt.mul
      ((hasDerivAt_gaussianPDFReal 0 1 (f x)).continuousAt.comp hfx)).mul
      ((continuousAt_const.add (hdfx.pow 2)).sqrt)
  simp only [boundaryIntegral_def]
  exact intervalIntegral.integral_hasDerivAt_left hi
    (by fun_prop : Measurable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2))).stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- The exact derivative of the Gaussian boundary comparison.
Writing `a = stripRadius w f x`, `y = f x` and `k = -deriv f x`, division by `φ(x)` gives
`(a²-x²)(1-Φ(y)) + k x φ(y) - w √(1+k²) φ(y)`. -/
theorem hasDerivAt_perimeterGap {w x : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfx : DifferentiableAt ℝ f x) (hdfx : ContinuousAt (deriv f) x) (hx : x ≤ w)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume x w) :
    HasDerivAt (perimeterGap w f)
      (gaussianPDFReal 0 1 x *
        (((stripRadius w f x) ^ 2 - x ^ 2) * (1 - cdf (gaussianReal 0 1) (f x)) -
          x * deriv f x * gaussianPDFReal 0 1 (f x) -
          w * Real.sqrt (1 + (deriv f x) ^ 2) * gaussianPDFReal 0 1 (f x))) x := by
  have ha := hasDerivAt_stripRadius hf hfx.continuousAt hx
  have hφa := (gaussianPDFReal_pos 0 1 (stripRadius w f x) one_ne_zero).ne'
  have hd := (hasDerivAt_boundaryIntegral hf hfx.continuousAt hdfx hi).const_mul w
  have ht := (((hasDerivAt_id x).mul
    (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f x)).comp x hfx.hasDerivAt).const_sub 1)).mul
      (hasDerivAt_gaussianPDFReal 0 1 x))
  have hs := ha.mul ((hasDerivAt_gaussianPDFReal 0 1 (stripRadius w f x)).comp x ha)
  simp only [perimeterGap_def]
  have h := (hd.add ht).sub hs
  simp only [Function.comp_def, sub_zero, NNReal.coe_one, div_one, id] at h
  convert h using 1
  · funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [Pi.mul_apply, id_eq]
    field_simp
    ring

/-- The remaining boundary integral tends to zero at the outer endpoint whenever its
Gaussian arc-length density is integrable up to that endpoint. -/
theorem tendsto_boundaryIntegral_nhdsLT {w b : ℝ} {f : ℝ → ℝ} (hb : b < w)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    Tendsto (boundaryIntegral w f) (𝓝[<] w) (𝓝 0) := by
  have hc := (intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff').mp hi)).continuousWithinAt (x := w) right_mem_uIcc
  rw [ContinuousWithinAt, uIcc_of_le hb.le, nhdsWithin_Icc_eq_nhdsLE hb] at hc
  simpa only [boundaryIntegral_def, intervalIntegral.integral_same] using
    hc.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

/-- If the profile tends to minus infinity at its outer endpoint, the normalized boundary
comparison tends to zero there. This includes profiles with an improper boundary integral. -/
theorem tendsto_perimeterGap_nhdsLT {w b : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hb : b < w)
    (hlim : Tendsto f (𝓝[<] w) atBot)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    Tendsto (perimeterGap w f) (𝓝[<] w) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[<] w) (𝓝 w) := nhdsWithin_le_nhds
  have hφ := (hasDerivAt_gaussianPDFReal 0 1 w).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] w ≤ 𝓝 w)
  have ha := (continuousAt_stripRadius hf le_rfl).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] w ≤ 𝓝 w)
  rw [stripRadius_self] at ha
  have hφa := (hasDerivAt_gaussianPDFReal 0 1 w).continuousAt.tendsto.comp ha
  have hT := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hlim)
  simpa only [perimeterGap_def, Function.comp_apply, mul_zero, sub_zero, mul_one, zero_add,
    sub_self] using
    ((tendsto_boundaryIntegral_nhdsLT hb hi).const_mul w).add ((hx.mul hT).mul hφ)
      |>.sub (ha.mul hφa)

end TauCeti.Probability.GaussianPlanar
