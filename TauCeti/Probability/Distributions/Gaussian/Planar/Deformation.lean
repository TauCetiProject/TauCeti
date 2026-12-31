/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Probability.Distributions.Gaussian.Planar.Mass
import Mathlib.Order.Monotone.Extension
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.Monotone.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Gaussian mass under a planar deformation

For a measurable even profile `f` on `(-w,w)`, fill the part of its hypograph with `|t| < x` by
entire vertical lines. The quantity `(1 + γ(Aₓ))/2` for the resulting set `Aₓ` is
`Φ(x) + ∫ t in x..w, Φ(f(t)) φ(t)`, where `Φ` and `φ` denote the standard normal distribution
function and density. Its Gaussian quantile is the half-width of the centered strip with the
same mass. These integral formulas make sense without smoothness or concavity at the endpoints.

This file gives the mass bounds, the equal-mass strip radius and its derivative, and the
variation of the boundary comparison used to compare Gaussian perimeters with strips. The Gaussian
arc-length density built from the pointwise derivative of a nonincreasing profile is integrable up
to the outer endpoint, where the boundary comparison has a limit given by the vertical side. The
integral of that density is the Gaussian length of the graph for sufficiently regular profiles, for
instance continuously differentiable ones, but not for every nonincreasing profile.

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
def stripLevel (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x +
    ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t

/-- The integral formula for the strip CDF level. -/
theorem stripLevel_def (w : ℝ) (f : ℝ → ℝ) :
    stripLevel w f = fun x ↦ cdf (gaussianReal 0 1) x +
      ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t := (rfl)

/-- For `0 ≤ x ≤ w` and a measurable even profile, the half-width of the centered strip
with the mass encoded by `stripLevel`. -/
def stripRadius (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (stripLevel w f x)

/-- The strip radius is the Gaussian quantile of the strip CDF level. -/
theorem stripRadius_def (w : ℝ) (f : ℝ → ℝ) :
    stripRadius w f = fun x ↦ (gaussianReal 0 1).quantile (stripLevel w f x) := (rfl)

/-- Filling all vertical lines gives the CDF level of the full strip. -/
@[simp] theorem stripLevel_self (w : ℝ) (f : ℝ → ℝ) :
    stripLevel w f w = cdf (gaussianReal 0 1) w := by
  simp [stripLevel_def]

/-- The strip CDF level at `x` depends only on the profile strictly between `x` and `w`. -/
theorem stripLevel_congr {w x : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (uIoo x w)) :
    stripLevel w f x = stripLevel w g x := by
  simp only [stripLevel_def]
  congr 1
  exact intervalIntegral.integral_congr_uIoo fun t ht ↦ by simp only [h ht]

/-- The strip radius at `x` depends only on the profile strictly between `x` and `w`. -/
theorem stripRadius_congr {w x : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (uIoo x w)) :
    stripRadius w f x = stripRadius w g x := by
  simp only [stripRadius_def, stripLevel_congr h]

private theorem integrableOn_cdf_comp_mul_gaussianPDFReal {f : ℝ → ℝ} {s : Set ℝ}
    (hf : AEMeasurable f (volume.restrict s)) :
    IntegrableOn (fun t ↦ cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t) s := by
  exact (integrable_gaussianPDFReal 0 1).integrableOn.bdd_mul
    ((monotone_cdf (gaussianReal 0 1)).measurable.comp_aemeasurable hf).aestronglyMeasurable
    (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)

private theorem cdf_comp_mul_gaussianPDFReal_nonneg (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t :=
  mul_nonneg (cdf_nonneg _ _) (gaussianPDFReal_nonneg _ _ _)

/-- The strip CDF level lies between the CDF values at the two endpoints, in either order.
The profile is arbitrary: no measurability is needed. -/
theorem stripLevel_mem_uIcc (w : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    stripLevel w f x ∈ uIcc (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) w) := by
  have ordered {w x : ℝ} (hx : x ≤ w) :
      stripLevel w f x ∈ Icc (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) w) := by
    have hnonneg : 0 ≤ ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t :=
      intervalIntegral.integral_nonneg hx fun t _ ↦ cdf_comp_mul_gaussianPDFReal_nonneg f t
    have hle : ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t ≤
        ∫ t in x..w, gaussianPDFReal 0 1 t := by
      simp only [intervalIntegral.integral_of_le hx]
      exact integral_mono_of_nonneg (ae_of_all _ (cdf_comp_mul_gaussianPDFReal_nonneg f))
        (integrable_gaussianPDFReal 0 1).integrableOn
        (ae_of_all _ fun t ↦ mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _) (cdf_le_one _ _))
    rw [← cdf_gaussianReal_sub_eq_intervalIntegral 0 one_ne_zero x w] at hle
    rw [stripLevel_def]
    constructor <;> linarith
  rcases le_total x w with hx | hx
  · exact Icc_subset_uIcc (ordered hx)
  · have hb := ordered hx
    simp only [stripLevel_def] at hb ⊢
    rw [intervalIntegral.integral_symm x w] at hb
    apply mem_uIcc_of_ge <;> linarith [hb.1, hb.2]

/-- When `x ≤ w`, the strip CDF level lies between the inner and outer strip CDF levels. -/
theorem stripLevel_mem_Icc {w x : ℝ} (f : ℝ → ℝ) (hx : x ≤ w) :
    stripLevel w f x ∈ Icc (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) w) := by
  simpa only [uIcc_of_le ((monotone_cdf _) hx)] using stripLevel_mem_uIcc w f x

/-- A profile nonincreasing on `[x,w)` bounds the strip CDF level by the mixture of the inner
and outer strip CDF levels, with mixing weight `Φ(f(x))`. No condition is imposed on `f`
outside `[x,w)`. -/
theorem stripLevel_le_of_antitoneOn {w x : ℝ} {f : ℝ → ℝ} (hx : x ≤ w)
    (hanti : AntitoneOn f (Ico x w)) :
    stripLevel w f x ≤ cdf (gaussianReal 0 1) (f x) * cdf (gaussianReal 0 1) w +
      (1 - cdf (gaussianReal 0 1) (f x)) * cdf (gaussianReal 0 1) x := by
  have hle : ∫ t in x..w, cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t ≤
      ∫ t in x..w, cdf (gaussianReal 0 1) (f x) * gaussianPDFReal 0 1 t := by
    simp only [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_of_nonneg (ae_of_all _ (cdf_comp_mul_gaussianPDFReal_nonneg f))
      ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    exact mul_le_mul_of_nonneg_right
      ((monotone_cdf _) (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1.le))
      (gaussianPDFReal_nonneg _ _ _)
  rw [intervalIntegral.integral_const_mul,
    ← cdf_gaussianReal_sub_eq_intervalIntegral 0 one_ne_zero x w] at hle
  rw [stripLevel_def]
  linarith

/-- The strip CDF level is strictly between zero and one for every profile and real input. -/
theorem stripLevel_mem_Ioo (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : stripLevel w f x ∈ Ioo 0 1 := by
  rcases mem_uIcc.mp (stripLevel_mem_uIcc w f x) with h | h
  · exact ⟨(cdf_gaussianReal_pos 0 one_ne_zero x).trans_le h.1,
      h.2.trans_lt (cdf_gaussianReal_lt_one 0 one_ne_zero w)⟩
  · exact ⟨(cdf_gaussianReal_pos 0 one_ne_zero w).trans_le h.1,
      h.2.trans_lt (cdf_gaussianReal_lt_one 0 one_ne_zero x)⟩

/-- The Gaussian CDF at the equal-mass strip radius is the strip CDF level. -/
@[simp] theorem cdf_stripRadius (w : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cdf (gaussianReal 0 1) (stripRadius w f x) = stripLevel w f x := by
  rw [stripRadius_def]
  exact cdf_quantile_gaussianReal 0 one_ne_zero (stripLevel_mem_Ioo w f x)

/-- An even planar hypograph of Gaussian mass `2 Φ(a) - 1` has initial strip radius `a`. -/
theorem stripRadius_zero_eq_of_measureReal_hypograph {w a : ℝ} {f : ℝ → ℝ} (hw : 0 ≤ w)
    (hf : AEMeasurable f (volume.restrict (Ioo (-w) w)))
    (he : ∀ᵐ t ∂volume.restrict (Ioo (-w) w), f (-t) = f t)
    (hm : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1} = 2 * cdf (gaussianReal 0 1) a - 1) :
    stripRadius w f 0 = a := by
  rw [measureReal_prod_gaussianReal_even_hypograph one_ne_zero hw hf he] at hm
  apply (strictMono_cdf_gaussianReal 0 one_ne_zero).injective
  simp only [cdf_stripRadius, stripLevel_def, cdf_gaussianReal_self 0 one_ne_zero]
  linarith

/-- The strip radius lies between the two endpoints, in either order. -/
theorem stripRadius_mem_uIcc (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : stripRadius w f x ∈ uIcc x w := by
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hb := stripLevel_mem_uIcc w f x
  rw [← cdf_stripRadius] at hb
  rcases mem_uIcc.mp hb with h | h
  · exact mem_uIcc_of_le (hmono.le_iff_le.mp h.1) (hmono.le_iff_le.mp h.2)
  · exact mem_uIcc_of_ge (hmono.le_iff_le.mp h.1) (hmono.le_iff_le.mp h.2)

/-- The radius of the equal-mass strip lies between the inner and outer radii. -/
theorem stripRadius_mem_Icc {w x : ℝ} (f : ℝ → ℝ) (hx : x ≤ w) :
    stripRadius w f x ∈ Icc x w := by
  simpa only [uIcc_of_le hx] using stripRadius_mem_uIcc w f x

/-- The radius of the final strip is its original half-width. -/
@[simp] theorem stripRadius_self (w : ℝ) (f : ℝ → ℝ) : stripRadius w f w = w := by
  simp only [stripRadius_def, stripLevel_self]
  exact quantile_cdf_gaussianReal 0 one_ne_zero w

/-- The strip CDF level varies continuously even for a merely almost everywhere measurable
profile. -/
theorem continuous_stripLevel (w : ℝ) {f : ℝ → ℝ} (hf : AEMeasurable f) :
    Continuous (stripLevel w f) := by
  have hi := integrableOn_univ.1 (integrableOn_cdf_comp_mul_gaussianPDFReal hf.restrict)
  have hc : Continuous fun t : ℝ ↦ cdf (gaussianReal 0 1) t :=
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  rw [stripLevel_def]
  convert hc.sub (hi.continuous_primitive w) using 1
  funext x
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_symm w]
  ring

/-- The strip radius varies continuously even for a merely almost everywhere measurable
profile. -/
theorem continuous_stripRadius (w : ℝ) {f : ℝ → ℝ} (hf : AEMeasurable f) :
    Continuous (stripRadius w f) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  simp only [stripRadius_def]
  exact (hasDerivAt_quantile_gaussianReal 0 1 (stripLevel_mem_Ioo w f x)).continuousAt.comp
    (continuous_stripLevel w hf).continuousAt

/-- The equal-mass radius is absolutely continuous all the way to the outer endpoint,
even if the profile is only almost everywhere measurable between `b` and `w`. -/
theorem absolutelyContinuousOnInterval_stripRadius {w b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (uIoc b w))) :
    AbsolutelyContinuousOnInterval (stripRadius w f) b w := by
  have hΦ : AbsolutelyContinuousOnInterval (cdf (gaussianReal 0 1)) b w :=
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).lipschitzOnWith.absolutelyContinuousOnInterval
  have hL : AbsolutelyContinuousOnInterval (stripLevel w f) b w := by
    rw [stripLevel_def]
    have hi := intervalIntegrable_iff.2 (integrableOn_cdf_comp_mul_gaussianPDFReal hf)
    exact hΦ.add (hi.absolutelyContinuousOnInterval_intervalIntegral_left right_mem_uIcc)
  rw [stripRadius_def]
  exact hL.comp_of_contDiffAt (φ := (gaussianReal 0 1).quantile) fun _ ⟨x, _, hx⟩ ↦
    (contDiffOn_quantile_gaussianReal 0 1 (n := 1)).contDiffAt
      (isOpen_Ioo.mem_nhds (hx ▸ stripLevel_mem_Ioo w f x))

/-- The rate of increase of the strip CDF level is the Gaussian density of the new vertical
line times the missing mass above the profile. The profile must be continuous at `x`. Otherwise it
is only required to be almost everywhere measurable between `x` and `w` and near `x`, and no further
regularity is needed at `w`. -/
theorem hasDerivAt_stripLevel {w x : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (uIoc x w)))
    (hfm : StronglyMeasurableAtFilter f (𝓝 x)) (hfx : ContinuousAt f x) :
    HasDerivAt (stripLevel w f)
      ((1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x) x := by
  have hc : ContinuousAt (fun t ↦ cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t) x := by
    exact ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f x)).continuousAt.comp hfx).mul
      (hasDerivAt_gaussianPDFReal 0 1 x).continuousAt
  obtain ⟨s, hs, hfs⟩ := hfm
  have hd := intervalIntegral.integral_hasDerivAt_left
    (intervalIntegrable_iff.2 (integrableOn_cdf_comp_mul_gaussianPDFReal hf))
    ⟨s, hs, (integrableOn_cdf_comp_mul_gaussianPDFReal hfs.aemeasurable).aestronglyMeasurable⟩ hc
  simp only [stripLevel_def]
  have h := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).add hd
  convert h using 1
  ring

/-- Derivative of the half-width of the strip with the deformed Gaussian mass, at a continuity point
`x` of the profile. The profile is also almost everywhere measurable between `x` and `w` and near
`x`. -/
theorem hasDerivAt_stripRadius {w x : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (uIoc x w)))
    (hfm : StronglyMeasurableAtFilter f (𝓝 x)) (hfx : ContinuousAt f x) :
    HasDerivAt (stripRadius w f)
      (((1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x) /
        gaussianPDFReal 0 1 (stripRadius w f x)) x := by
  simp only [stripRadius_def]
  simpa only [Function.comp_def, div_eq_mul_inv, mul_comm] using
    (hasDerivAt_quantile_gaussianReal 0 1 (stripLevel_mem_Ioo w f x)).comp x
      (hasDerivAt_stripLevel hf hfm hfx)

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

/-- The boundary integral from `x` to `w` depends only on the profile strictly between `x` and
`w`. -/
theorem boundaryIntegral_congr {w x : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (uIoo x w)) :
    boundaryIntegral w f x = boundaryIntegral w g x := by
  simp only [boundaryIntegral_def]
  exact intervalIntegral.integral_congr_uIoo fun t ht ↦ by
    simp only [h ht, h.deriv isOpen_Ioo ht]

/-- For an even profile, the real Bochner integral of the Gaussian graph density over
`(-w,w)` is twice its integral over `(0,w)`. Both integrals default to zero when the density
is not integrable on `(-w,w)`. -/
theorem setIntegral_eq_two_mul_boundaryIntegral {w : ℝ} {f : ℝ → ℝ} (hw : 0 ≤ w)
    (heven : ∀ x ∈ Ioo (-w) w, f (-x) = f x) :
    (∫ x in Ioo (-w) w, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      Real.sqrt (1 + deriv f x ^ 2)) = 2 * boundaryIntegral w f 0 := by
  rw [setIntegral_Ioo_eq_two_smul_of_even hw, smul_eq_mul, boundaryIntegral_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [gaussianPDFReal_zero_neg, heven x hx,
    deriv_neg_eq_neg_of_eventually_even ((isOpen_Ioo.eventually_mem hx).mono heven), neg_sq]

/-- The Gaussian arc-length density of a nonincreasing profile, formed with the pointwise
derivative, is integrable, however steep the profile is near the endpoints. The endpoints may come
in either order. For sufficiently regular profiles, for instance continuously differentiable ones,
this says that the graph has finite Gaussian length. -/
theorem intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn {w b : ℝ} {f : ℝ → ℝ}
    (hanti : AntitoneOn f (uIoo b w)) :
    IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w := by
  wlog hbw : b ≤ w generalizing b w
  · exact (this (uIoo_comm b w ▸ hanti) (le_of_not_ge hbw)).symm
  rw [uIoo_of_le hbw] at hanti
  have hfm := aemeasurable_restrict_of_antitoneOn (μ := volume) measurableSet_Ioo hanti
  -- Extend the bounded monotone function `-Φ ∘ f` from `(b, w)` to the line.
  obtain ⟨g, hg, hfg⟩ :=
    MonotoneOn.exists_monotone_extension
      ((monotone_cdf (gaussianReal 0 1)).comp_antitoneOn hanti).neg
      ⟨-1, by rintro _ ⟨t, _, rfl⟩; exact neg_le_neg (cdf_le_one _ (f t))⟩
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact neg_nonpos.2 (cdf_nonneg _ (f t))⟩
  have hgi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hbw).1
    (hg.monotoneOn _).intervalIntegrable_deriv
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioo b w), DifferentiableAt ℝ f t := by
    simpa only [ae_restrict_iff' measurableSet_Ioo, isOpen_Ioo.interior_eq,
      differentiableAt_fun_neg_iff] using hanti.neg.ae_differentiableAt_of_mem_interior
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioo b w),
      |deriv g t| = gaussianPDFReal 0 1 (f t) * |deriv f t| := by
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hgf : g =ᶠ[𝓝 t] fun t ↦ -cdf (gaussianReal 0 1) (f t) :=
      hfg.symm.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2)
    have hd : HasDerivAt (fun t ↦ -cdf (gaussianReal 0 1) (f t))
        (-(gaussianPDFReal 0 1 (f t) * deriv f t)) t :=
      ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f t)).comp t ht.hasDerivAt).fun_neg
    rw [hgf.deriv_eq, hd.deriv, abs_neg, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hbw]
  refine ((integrableOn_const (C := gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 0) (by simp)).add
    (hgi.abs.const_mul (gaussianPDFReal 0 1 0))).mono'
      (by fun_prop : AEMeasurable _ _).aestronglyMeasurable ?_
  filter_upwards [hderiv] with t ht
  have hφ (r : ℝ) := gaussianPDFReal_nonneg 0 1 r
  have hsqrt := sub_le_iff_le_add'.1 (Real.sqrt_one_add_sq_sub_one_le_abs (deriv f t))
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ _) (hφ _)) (Real.sqrt_nonneg _)),
    Pi.add_apply, ht]
  calc
    _ ≤ gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 (f t) * (1 + |deriv f t|) := by
      gcongr
      · exact mul_nonneg (hφ _) (hφ _)
      · exact hφ _
      · exact gaussianPDFReal_le_self 0 1 t
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (gaussianPDFReal_le_self 0 1 (f t)) (hφ 0)]

/-- Half of the weighted Gaussian perimeter comparison: `w` times the half-perimeter of the
remaining graph, plus `x` times the half-perimeter of the vertical boundary at `±x`, minus
`a` times the half-perimeter `φ(a)` of the equal-mass strip, where `a = stripRadius w f x`.
The geometric interpretation applies for `0 ≤ x ≤ w` and an even profile. -/
def perimeterGap (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  w * boundaryIntegral w f x +
    x * (1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x -
    stripRadius w f x * gaussianPDFReal 0 1 (stripRadius w f x)

/-- The boundary comparison in terms of its three contributions. -/
theorem perimeterGap_def (w : ℝ) (f : ℝ → ℝ) :
    perimeterGap w f = fun x ↦ w * boundaryIntegral w f x +
      x * (1 - cdf (gaussianReal 0 1) (f x)) * gaussianPDFReal 0 1 x -
      stripRadius w f x * gaussianPDFReal 0 1 (stripRadius w f x) := (rfl)

/-- The boundary comparison at `x` depends only on the profile at `x` and strictly between `x` and
`w`. -/
theorem perimeterGap_congr {w x : ℝ} {f g : ℝ → ℝ} (hx : f x = g x) (h : EqOn f g (uIoo x w)) :
    perimeterGap w f x = perimeterGap w g x := by
  simp only [perimeterGap_def, boundaryIntegral_congr h, stripRadius_congr h, hx]

/-- Differentiating the unfilled boundary removes its Gaussian arc-length density at `x`, if the
profile is almost everywhere measurable near `x`, the profile and its derivative are continuous at
`x`, and the density is integrable between `x` and `w`. The integral may be improper at the fixed
endpoint `w`. -/
theorem hasDerivAt_boundaryIntegral {w x : ℝ} {f : ℝ → ℝ}
    (hfm : StronglyMeasurableAtFilter f (𝓝 x)) (hfx : ContinuousAt f x)
    (hdfx : ContinuousAt (deriv f) x)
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
  obtain ⟨s, hs, hfs⟩ := hfm
  have hfs := hfs.aemeasurable
  simp only [boundaryIntegral_def]
  exact intervalIntegral.integral_hasDerivAt_left hi
    ⟨s, hs, (by fun_prop : AEMeasurable _ _).aestronglyMeasurable⟩ hc

/-- The exact derivative of the Gaussian boundary comparison at any differentiability
point of the profile where the graph integral has its expected derivative. The profile is
almost everywhere measurable between `x` and `w` and near `x`.
Writing `a = stripRadius w f x`, `y = f x` and `k = -deriv f x`, division by `φ(x)` gives
`(a²-x²)(1-Φ(y)) + k x φ(y) - w √(1+k²) φ(y)`. -/
theorem hasDerivAt_perimeterGap {w x : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (uIoc x w)))
    (hfm : StronglyMeasurableAtFilter f (𝓝 x)) (hfx : DifferentiableAt ℝ f x)
    (hB : HasDerivAt (boundaryIntegral w f)
      (-(gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
        Real.sqrt (1 + (deriv f x) ^ 2))) x) :
    HasDerivAt (perimeterGap w f)
      (gaussianPDFReal 0 1 x *
        (((stripRadius w f x) ^ 2 - x ^ 2) * (1 - cdf (gaussianReal 0 1) (f x)) -
          x * deriv f x * gaussianPDFReal 0 1 (f x) -
          w * Real.sqrt (1 + (deriv f x) ^ 2) * gaussianPDFReal 0 1 (f x))) x := by
  have ha := hasDerivAt_stripRadius hf hfm hfx.continuousAt
  have hφa := (gaussianPDFReal_pos 0 1 (stripRadius w f x) one_ne_zero).ne'
  have ht := (((hasDerivAt_id x).mul
    (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f x)).comp x hfx.hasDerivAt).const_sub 1)).mul
      (hasDerivAt_gaussianPDFReal 0 1 x))
  have hs := ha.mul ((hasDerivAt_gaussianPDFReal 0 1 (stripRadius w f x)).comp x ha)
  simp only [perimeterGap_def]
  have h := ((hB.const_mul w).add ht).sub hs
  simp only [Function.comp_def, sub_zero, NNReal.coe_one, div_one, id] at h
  convert h using 1
  · funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [Pi.mul_apply, id_eq]
    field_simp
    ring

/-- The boundary integral varies continuously up to both endpoints of an interval on which its
Gaussian arc-length density is integrable. -/
theorem continuousOn_boundaryIntegral {w b : ℝ} {f : ℝ → ℝ}
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    ContinuousOn (boundaryIntegral w f) (uIcc b w) := by
  rw [boundaryIntegral_def]
  exact intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').mp hi)

/-- If the profile is absolutely continuous between `a` and `b`, then so is the boundary comparison.
Here `b` lies between `a` and `w` and may equal `w`, the profile is almost everywhere measurable
between `a` and `w`, and its Gaussian arc-length density is integrable there. -/
theorem absolutelyContinuousOnInterval_perimeterGap {w a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (uIoc a w)))
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume a w) (hb : b ∈ uIcc a w) :
    AbsolutelyContinuousOnInterval (perimeterGap w f) a b := by
  have hB : AbsolutelyContinuousOnInterval (boundaryIntegral w f) a b := by
    rw [boundaryIntegral_def]
    exact (hi.absolutelyContinuousOnInterval_intervalIntegral_left right_mem_uIcc).mono
      (uIcc_subset_uIcc_left hb)
  have ha := (absolutelyContinuousOnInterval_stripRadius hf).mono (uIcc_subset_uIcc_left hb)
  have hφ : ContDiff ℝ 1 (gaussianPDFReal 0 1) := contDiff_gaussianPDFReal _ _
  have hx : AbsolutelyContinuousOnInterval (fun x ↦ x) a b :=
    contDiffOn_id.absolutelyContinuousOnInterval
  have h1 : AbsolutelyContinuousOnInterval (fun _ ↦ (1 : ℝ)) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hΦ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).comp_absolutelyContinuousOnInterval hac
  rw [perimeterGap_def]
  exact ((hB.const_mul w).add ((hx.mul (h1.sub hΦ)).mul
    hφ.contDiffOn.absolutelyContinuousOnInterval)).sub
      (ha.mul (ha.comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt))

/-- **Integrating a derivative bound for the boundary comparison.** If the boundary comparison has
nonpositive derivative at almost every point between `a` and `b`, then its value at `b` is at most
its value at `a`. The profile is absolutely continuous on `[a, b]`, so it may have corners. Between
`a` and `w` it is almost everywhere measurable and its Gaussian arc-length density is integrable. -/
theorem perimeterGap_le_of_ae_deriv_nonpos {w a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hb : b ≤ w)
    (hf : AEMeasurable f (volume.restrict (uIoc a w)))
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume a w)
    (hd : ∀ᵐ x ∂volume.restrict (Ioo a b), deriv (perimeterGap w f) x ≤ 0) :
    perimeterGap w f b ≤ perimeterGap w f a := by
  have hG := absolutelyContinuousOnInterval_perimeterGap hf hac hi (Icc_subset_uIcc ⟨hab, hb⟩)
  rw [← sub_nonpos, ← hG.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  exact integral_nonpos_of_ae hd

/-- The remaining boundary integral tends to zero at the outer endpoint whenever its
Gaussian arc-length density is integrable up to that endpoint. -/
theorem tendsto_boundaryIntegral_nhdsLT {w b : ℝ} {f : ℝ → ℝ} (hb : b < w)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    Tendsto (boundaryIntegral w f) (𝓝[<] w) (𝓝 0) := by
  have hc := (continuousOn_boundaryIntegral hi).continuousWithinAt (x := w) right_mem_uIcc
  rw [ContinuousWithinAt, uIcc_of_le hb.le, nhdsWithin_Icc_eq_nhdsLE hb,
    boundaryIntegral_self] at hc
  exact hc.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

/-- If `Φ(f(x))` tends to `c` at the outer endpoint, the weighted boundary comparison tends to
`-w c φ(w)` there. The number `c φ(w)` is the Gaussian length of the part of the vertical line
through the endpoint below the limiting height. -/
theorem tendsto_perimeterGap_nhdsLT_of_tendsto_cdf {w b c : ℝ} {f : ℝ → ℝ} (hb : b < w)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    Tendsto (perimeterGap w f) (𝓝[<] w) (𝓝 (-(w * (c * gaussianPDFReal 0 1 w)))) := by
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[<] w) (𝓝 w) := nhdsWithin_le_nhds
  have hφ := (hasDerivAt_gaussianPDFReal 0 1 w).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] w ≤ 𝓝 w)
  have ha : Tendsto (stripRadius w f) (𝓝[<] w) (𝓝 w) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds
      (eventually_mem_nhdsWithin.mono fun _ h ↦ (stripRadius_mem_Icc f (le_of_lt h)).1)
      (eventually_mem_nhdsWithin.mono fun _ h ↦ (stripRadius_mem_Icc f (le_of_lt h)).2)
  have hφa := (hasDerivAt_gaussianPDFReal 0 1 w).continuousAt.tendsto.comp ha
  have h := (((tendsto_boundaryIntegral_nhdsLT hb hi).const_mul w).add
    ((hx.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim)).mul hφ)).sub (ha.mul hφa)
  rw [perimeterGap_def]
  exact h.trans_eq (congrArg 𝓝 (by ring))

/-- If the profile tends to minus infinity at its outer endpoint, the weighted boundary
comparison tends to zero there. This includes profiles with an improper boundary integral. -/
theorem tendsto_perimeterGap_nhdsLT {w b : ℝ} {f : ℝ → ℝ} (hb : b < w)
    (hlim : Tendsto f (𝓝[<] w) atBot)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    Tendsto (perimeterGap w f) (𝓝[<] w) (𝓝 0) := by
  simpa using tendsto_perimeterGap_nhdsLT_of_tendsto_cdf hb
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hlim) hi

end TauCeti.Probability.GaussianPlanar
