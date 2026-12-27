/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Gaussian boundary length of a planar hypograph

For a smooth planar hypograph, the lower outer Gaussian Minkowski content dominates
the Gaussian arc length of its graph. For an even profile the graph term is twice
`boundaryIntegral w f 0`. The two vertical sides at `±w` give an additional contribution
from points whose first coordinate lies outside the strip.

At each differentiability point, translate a nearby vertical section by a vector of length
`h` in the outward normal direction. The resulting section gains height
`h √(1 + f'²) + o(h)`. Fatou's lemma adds these gains without any uniform control of
the slopes near the endpoints. Where the profile is not differentiable, vertical
translation alone gives the bound with Lean's default derivative zero.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Theorem 2 and its use in Theorem 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric Real
open scoped ENNReal Topology

namespace TauCeti.Probability.GaussianPlanar

variable {A : Set (EuclideanSpace ℝ (Fin 2))} {D : Set ℝ} {f : ℝ → ℝ}

/-- Sending a pair of independent standard normal variables to its Euclidean coordinate
vector gives the standard Gaussian in the plane. -/
theorem measurePreserving_prod_gaussianReal :
    MeasurePreserving (fun p : ℝ × ℝ ↦ !₂[p.1, p.2])
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (stdGaussian _) := by
  have hp := (measurePreserving_toLp_pi_gaussianReal (ι := Fin 2)).comp
    ((measurePreserving_finTwoArrow (gaussianReal 0 1)).symm MeasurableEquiv.finTwoArrow)
  convert hp using 1
  funext p
  ext i
  fin_cases i <;> simp

/-- The Gaussian mass of a measurable planar set is the integral of the Gaussian masses
of its vertical sections against the standard normal density. -/
theorem stdGaussian_fin_two_eq_lintegral (hA : MeasurableSet A) :
    stdGaussian _ A = ∫⁻ x, gaussianPDF 0 1 x *
      gaussianReal 0 1 {y | !₂[x, y] ∈ A} := by
  have hp := measurePreserving_prod_gaussianReal
  rw [← hp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply (hp.measurable hA)]
  nth_rw 1 [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
    (measurable_measure_prodMk_left (hp.measurable hA))]
  rfl

private theorem exists_normal_shift (f : ℝ → ℝ) (x : ℝ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      HasDerivAt (fun h ↦ f (x + h * a) + h * b) (√(1 + deriv f x ^ 2)) 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · let c := √(1 + deriv f x ^ 2)
    have hc : 0 < c := by unfold c; positivity
    have hc2 : c ^ 2 = 1 + deriv f x ^ 2 := sq_sqrt (by positivity)
    refine ⟨deriv f x / c, 1 / c, ?_, ?_⟩
    · field_simp
      linarith
    · have h := hd.hasDerivAt.comp_of_eq 0
        (((hasDerivAt_id' (0 : ℝ)).mul_const (deriv f x / c)).const_add x) (by simp)
      have heq : deriv f x * (1 * (deriv f x / c)) + 1 * (1 / c) = c := by
        field_simp
        linarith
      have ht := h.add ((hasDerivAt_id' (0 : ℝ)).mul_const (1 / c))
      rw [heq] at ht
      exact ht
  · refine ⟨0, 1, by norm_num, ?_⟩
    simpa [deriv_zero_of_not_differentiableAt hd] using
      (hasDerivAt_id' (0 : ℝ)).const_add (f x)

private theorem mem_cthickening_of_shift {x y a b h : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hh : 0 ≤ h) (hz : !₂[x + h * a, y - h * b] ∈ A) :
    !₂[x, y] ∈ cthickening h A := by
  refine mem_cthickening_of_dist_le _ _ _ _ hz ?_
  rw [← sq_le_sq₀ dist_nonneg hh, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp
  nlinarith [congrArg (fun t ↦ h ^ 2 * t) hab]

private theorem le_liminf_section (hD : IsOpen D)
    (hf : ∀ x ∈ D, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x) {x : ℝ} (hx : x ∈ D) :
    ENNReal.ofReal (gaussianPDFReal 0 1 (f x) * √(1 + deriv f x ^ 2)) ≤
      liminf (fun h : ℝ ↦ gaussianReal 0 1
        {y | !₂[x, y] ∈ cthickening h A \ A} / ENNReal.ofReal h) (𝓝[>] 0) := by
  obtain ⟨a, b, hab, hd⟩ := exists_normal_shift f x
  let g (h : ℝ) := f (x + h * a) + h * b
  have hc := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f x)).comp_of_eq 0 hd (by simp)
  have ht : Tendsto (fun h ↦ (cdf (gaussianReal 0 1) (g h) -
      cdf (gaussianReal 0 1) (f x)) / h) (𝓝[>] 0)
      (𝓝 (gaussianPDFReal 0 1 (f x) * √(1 + deriv f x ^ 2))) := by
    simpa [g, smul_eq_mul, div_eq_inv_mul] using hc.tendsto_slope_zero_right
  refine (ENNReal.tendsto_ofReal ht).liminf_eq.symm.trans_le (liminf_le_liminf ?_)
  have hx' : ∀ᶠ h : ℝ in 𝓝[>] 0, x + h * a ∈ D := by
    have hl : Tendsto (fun h : ℝ ↦ x + h * a) (𝓝[>] 0) (𝓝 x) := by
      have ht₀ : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (ht₀.mul_const a).const_add x
    exact hl.eventually (hD.eventually_mem hx)
  filter_upwards [self_mem_nhdsWithin, hx'] with h (hh : 0 < h) hxh
  rw [ENNReal.ofReal_div_of_pos hh]
  apply ENNReal.div_le_div_right
  rcases le_total (f x) (g h) with hle | hle
  · rw [← Measure.measureReal_Ioc_eq_cdf_sub _ hle, ofReal_measureReal]
    refine measure_mono fun y hy ↦ ⟨mem_cthickening_of_shift hab hh.le ?_, ?_⟩
    · exact (hf _ hxh _).2 (sub_le_iff_le_add.mpr hy.2)
    · exact fun hy' ↦ hy.1.not_ge ((hf x hx y).1 hy')
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (monotone_cdf _ hle))]
    exact zero_le

/-- The lower Gaussian Minkowski content above an open horizontal domain dominates the
Gaussian graph integral there. Only the vertical sections inside the domain are prescribed.
At points of nondifferentiability the integrand counts the horizontal projection. -/
theorem lintegral_le_liminf_stdGaussian_cthickening_sdiff (hA : MeasurableSet A)
    (hD : IsOpen D) (hf : ∀ x ∈ D, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x) :
    (∫⁻ x in D, ENNReal.ofReal (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
        √(1 + deriv f x ^ 2))) ≤
      liminf (fun h : ℝ ↦ stdGaussian _ ((cthickening h A \ A) ∩ {z | z 0 ∈ D}) /
        ENNReal.ofReal h) (𝓝[>] 0) := by
  let B (h : ℝ) := (cthickening h A \ A) ∩ {z | z 0 ∈ D}
  have hm (h) : MeasurableSet (B h) :=
    ((isClosed_cthickening.measurableSet).diff hA).inter
      (hD.measurableSet.preimage (by fun_prop))
  let F (h x : ℝ) := gaussianPDF 0 1 x * gaussianReal 0 1 {y | !₂[x, y] ∈ B h}
  have hmF (h) : Measurable (F h) := by
    have hp := measurePreserving_prod_gaussianReal.measurable
    exact (measurable_gaussianPDF _ _).mul (measurable_measure_prodMk_left (hp (hm h)))
  have heq (h : ℝ) : stdGaussian _ (B h) / ENNReal.ofReal h =
      ∫⁻ x, F h x / ENNReal.ofReal h := by
    rw [stdGaussian_fin_two_eq_lintegral (hm h), div_eq_mul_inv, ← lintegral_mul_const _ (hmF h)]
    simp only [div_eq_mul_inv]
  simp only [B] at heq
  simp_rw [heq]
  refine le_trans ?_ (lintegral_liminf_le fun h ↦ (hmF h).div_const (ENNReal.ofReal h))
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral D _)
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  have hs (h : ℝ) : {y | !₂[x, y] ∈ B h} = {y | !₂[x, y] ∈ cthickening h A \ A} := by
    ext y
    simp [B, hx]
  simp only [F, hs, mul_div_assoc, mul_assoc, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  rw [ENNReal.liminf_const_mul_of_ne_top gaussianPDF_ne_top, gaussianPDF_def]
  gcongr
  exact le_liminf_section hD hf hx

variable {w d : ℝ} {S : Set ℝ}

private theorem side_subset (hw : 0 ≤ w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hside : ∀ y ∈ S, ∀ t : ℝ, |t| = w → !₂[t, y] ∈ closure A) {h : ℝ} (hh : 0 < h) :
    ((|·|) ⁻¹' Ioc w (w + h)) ×ˢ S ⊆ (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹'
      ((cthickening h A \ A) \ {z | z 0 ∈ Ioo (-w) w}) := by
  rintro ⟨x, y⟩ ⟨hx₁, hy⟩
  obtain ⟨hx, hx'⟩ : w < |x| ∧ |x| ≤ w + h := hx₁
  have ht : ∃ t : ℝ, |t| = w ∧ |x - t| ≤ h := by
    rcases le_total 0 x with hx₀ | hx₀
    · rw [abs_of_nonneg hx₀] at hx hx'
      exact ⟨w, abs_of_nonneg hw, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos hx₀] at hx hx'
      exact ⟨-w, by rw [abs_neg, abs_of_nonneg hw], abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨t, ht, hxt⟩ := ht
  refine ⟨⟨?_, fun hz ↦ hx.not_ge (hstrip _ hz)⟩, fun hz ↦ hx.not_ge (abs_lt.mpr hz).le⟩
  rw [← cthickening_closure]
  refine mem_cthickening_of_dist_le !₂[x, y] _ _ _ (hside y hy t ht) ?_
  rw [← sq_le_sq₀ dist_nonneg hh.le, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simpa using pow_le_pow_left₀ (abs_nonneg _) hxt 2

private theorem interior_mass_le (hA : MeasurableSet A) (hw : 0 ≤ w)
    (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hside : ∀ y ∈ S, ∀ t : ℝ, |t| = w → !₂[t, y] ∈ closure A) {h : ℝ} (hh : 0 < h) :
    (stdGaussian _).real ((cthickening h A \ A) ∩ {z | z 0 ∈ Ioo (-w) w}) / h ≤
      ((stdGaussian _).real (cthickening h A) - (stdGaussian _).real A) / h -
        2 * ((cdf (gaussianReal 0 1) (w + h) - cdf (gaussianReal 0 1) w) / h) *
          (gaussianReal 0 1).real S := by
  let B := cthickening h A \ A
  let U := {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo (-w) w}
  have hU : MeasurableSet U := measurableSet_Ioo.preimage (by fun_prop)
  have hp := measurePreserving_prod_gaussianReal
  have hB : MeasurableSet (B \ U) := (isClosed_cthickening.measurableSet.diff hA).diff hU
  have hs := measureReal_mono (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (side_subset hw hstrip hside hh)
  have habs : Measurable (fun x : ℝ ↦ |x|) := by fun_prop
  rw [hp.measureReal_preimage hB.nullMeasurableSet, measureReal_prod_prod,
    ← map_measureReal_apply habs measurableSet_Ioc,
    Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith : w ≤ w + h),
    Measure.cdf_map_abs_of_isNegInvariant _ (by linarith : 0 ≤ w + h),
    Measure.cdf_map_abs_of_isNegInvariant _ hw] at hs
  have hadd := measureReal_inter_add_sdiff (μ := stdGaussian _) (s := B) hU
  simp only [U, B] at hs hadd
  rw [measureReal_sdiff (self_subset_cthickening A) hA] at hadd
  field_simp
  linarith

private theorem lintegral_le_of_tendsto (hA : MeasurableSet A) (hw : 0 ≤ w)
    (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x)
    (hside : ∀ y ∈ S, ∀ t : ℝ, |t| = w → !₂[t, y] ∈ closure A)
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian _).real (cthickening h A) - (stdGaussian _).real A) / h)
      (𝓝[>] 0) (𝓝 d)) :
    (∫⁻ x in Ioo (-w) w, ENNReal.ofReal (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      √(1 + deriv f x ^ 2))) ≤
      ENNReal.ofReal (d - 2 * gaussianPDFReal 0 1 w * (gaussianReal 0 1).real S) ∧
    0 ≤ d - 2 * gaussianPDFReal 0 1 w * (gaussianReal 0 1).real S := by
  have ht : Tendsto (fun h ↦ (cdf (gaussianReal 0 1) (w + h) - cdf (gaussianReal 0 1) w) / h)
      (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 w)) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).tendsto_slope_zero_right
  have hl := hd.sub ((ht.const_mul 2).mul_const ((gaussianReal 0 1).real S))
  constructor
  · refine (lintegral_le_liminf_stdGaussian_cthickening_sdiff hA isOpen_Ioo hf).trans
      (le_trans (liminf_le_liminf ?_) (ENNReal.tendsto_ofReal hl).liminf_eq.le)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hi := ENNReal.ofReal_le_ofReal (interior_mass_le hA hw hstrip hside hh)
    rw [ENNReal.ofReal_div_of_pos hh, ofReal_measureReal] at hi
    exact hi
  · refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (div_nonneg measureReal_nonneg hh.le).trans (interior_mass_le hA hw hstrip hside hh)

/-- For a hypograph in a strip of half-width `w`, the Gaussian graph integral over the
open strip plus the two vertical contributions is at most the outer Gaussian content
`d`. The two sides can contain an arbitrary common set of heights `S` in the closure.
Taking `S = ∅` covers profiles tending to minus infinity at both ends. Finiteness of
the content implies integrability of the graph density, even at unbounded slopes. -/
theorem integrableOn_and_integral_add_le_of_tendsto_stdGaussian_cthickening
    (hA : MeasurableSet A) (hw : 0 ≤ w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x)
    (hside : ∀ y ∈ S, ∀ t : ℝ, |t| = w → !₂[t, y] ∈ closure A)
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian _).real (cthickening h A) - (stdGaussian _).real A) / h)
      (𝓝[>] 0) (𝓝 d)) :
    IntegrableOn (fun x ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      √(1 + deriv f x ^ 2)) (Ioo (-w) w) ∧
    (∫ x in Ioo (-w) w, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      √(1 + deriv f x ^ 2)) + 2 * gaussianPDFReal 0 1 w * (gaussianReal 0 1).real S ≤ d := by
  obtain ⟨hl, hpos⟩ := lintegral_le_of_tendsto hA hw hstrip hf hside hd
  have hm : AEMeasurable f (volume.restrict (Ioo (-w) w)) := by
    refine aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo (measurable_of_Ici ?_)
    intro y
    have heq : (fun x : Ioo (-w) w ↦ f x) ⁻¹' Ici y =
        (fun x : Ioo (-w) w ↦ !₂[(x : ℝ), y]) ⁻¹' A :=
      Set.ext fun x ↦ (hf x x.property y).symm
    rw [heq]
    exact hA.preimage (by fun_prop)
  have hg : AEMeasurable (fun x ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      √(1 + deriv f x ^ 2)) (volume.restrict (Ioo (-w) w)) :=
    ((measurable_gaussianPDFReal 0 1).aemeasurable.mul
      ((measurable_gaussianPDFReal 0 1).comp_aemeasurable hm)).mul
      ((measurable_const.add ((measurable_deriv f).pow_const 2)).sqrt.aemeasurable)
  have hn : ∀ᵐ x ∂volume.restrict (Ioo (-w) w), 0 ≤ gaussianPDFReal 0 1 x *
      gaussianPDFReal 0 1 (f x) * √(1 + deriv f x ^ 2) :=
    .of_forall fun x ↦ mul_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..)) (sqrt_nonneg _)
  refine ⟨⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2
    (hl.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [← le_sub_iff_add_le, integral_eq_lintegral_of_nonneg_ae hn hg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hpos hl

/-- For an even profile the graph contribution is twice the half-boundary integral
used in the strip comparison. A vertical side with heights `S` contributes
`φ(w) γ(S)` on each end. No differentiability or endpoint limits are assumed. -/
theorem two_mul_boundaryIntegral_add_le_of_tendsto_stdGaussian_cthickening
    (hA : MeasurableSet A) (hw : 0 ≤ w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x)
    (heven : ∀ x ∈ Ioo (-w) w, f (-x) = f x)
    (hside : ∀ y ∈ S, ∀ t : ℝ, |t| = w → !₂[t, y] ∈ closure A)
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian _).real (cthickening h A) - (stdGaussian _).real A) / h)
      (𝓝[>] 0) (𝓝 d)) :
    2 * boundaryIntegral w f 0 + 2 * gaussianPDFReal 0 1 w * (gaussianReal 0 1).real S ≤ d := by
  obtain ⟨-, hle⟩ := integrableOn_and_integral_add_le_of_tendsto_stdGaussian_cthickening
    hA hw hstrip hf hside hd
  let G (x : ℝ) := gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) * √(1 + deriv f x ^ 2)
  have heq : (∫ x in Ioo (-w) w, G x) = 2 * ∫ x in 0..w, G x := by
    calc
      _ = ∫ x in Ioo (-w) w, G |x| := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rcases le_total 0 x with hx₀ | hx₀
        · rw [abs_of_nonneg hx₀]
        have hlocal : (fun t ↦ f (-t)) =ᶠ[𝓝 x] f := (isOpen_Ioo.eventually_mem hx).mono heven
        have hd' := hlocal.deriv_eq
        rw [deriv_comp_neg] at hd'
        simp only [abs_of_nonpos hx₀, G, gaussianPDFReal_zero_neg, heven x hx, ← hd', neg_sq]
      _ = ∫ x in (-w)..w, G |x| := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      _ = 2 * ∫ x in 0..w, G |x| :=
        intervalIntegral.integral_eq_two_smul_of_even (g := fun x ↦ G |x|)
          (.of_forall fun x ↦ by rw [abs_neg]) w
      _ = _ := by
        congr 1
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hw] at hx
        rw [abs_of_nonneg hx.1]
  rw [boundaryIntegral_def, ← heq]
  exact hle

end TauCeti.Probability.GaussianPlanar
