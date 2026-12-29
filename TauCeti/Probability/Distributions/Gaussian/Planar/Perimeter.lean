/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.Deriv.NormalShift
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.MinkowskiContent
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Planar.Mass
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Topology.Algebra.Module.AddSMul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Gaussian boundary length of a planar hypograph

For a planar hypograph `y ≤ f x`, the lower outer Gaussian Minkowski content dominates the
integral of `φ(x) φ(f x) √(1 + f'(x)²)`, where `φ` is the standard normal density. For a smooth
profile this graph integral is the Gaussian arc length of the graph. The bound is an
inequality of extended nonnegative numbers, and the graph integral may be infinite.

For a hypograph in a strip of half-width `w`, the vertical sides at `w` and `-w` contribute
`φ(w) (γ(S₁) + γ(S₂))` in addition, where `γ` is the standard normal law and `S₁`, `S₂` are sets
of heights in the closure on the right and left side. This contribution comes from points whose
first coordinate lies outside the strip.

For an even profile with limiting vertical mass `c = lim Φ(f(x))` as `x` approaches `w`
from below, both sides contribute at least `c φ(w)` each. The resulting bound for open
neighborhoods applies even when no derivative of neighborhood mass is known.

Suppose moreover that the difference quotients of the Gaussian mass of the closed
neighborhoods have a finite limit. Then the graph density is integrable, and the graph integral
of an even profile is twice the real number `boundaryIntegral w f 0`. Evenness alone does not
give this: when the density is not integrable, the graph integral is infinite but
`boundaryIntegral w f 0 = 0`.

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

private theorem le_liminf_section (hD : IsOpen D)
    (hf : ∀ x ∈ D, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x) {x : ℝ} (hx : x ∈ D) :
    ENNReal.ofReal (gaussianPDFReal 0 1 (f x) * √(1 + deriv f x ^ 2)) ≤
      liminf (fun h : ℝ ↦ gaussianReal 0 1
        {y | !₂[x, y] ∈ cthickening h A \ A} / ENNReal.ofReal h) (𝓝[>] 0) := by
  obtain ⟨a, b, hab, hd⟩ := exists_unit_hasDerivAt_shift f x
  let g (h : ℝ) := f (x + h * a) + h * b
  have hc := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f x)).comp_of_eq 0 hd (by simp)
  have ht : Tendsto (fun h ↦ (cdf (gaussianReal 0 1) (g h) -
      cdf (gaussianReal 0 1) (f x)) / h) (𝓝[>] 0)
      (𝓝 (gaussianPDFReal 0 1 (f x) * √(1 + deriv f x ^ 2))) := by
    simpa [g, smul_eq_mul, div_eq_inv_mul] using hc.tendsto_slope_zero_right
  refine (ENNReal.tendsto_ofReal ht).liminf_eq.symm.trans_le (liminf_le_liminf ?_)
  have hx' : ∀ᶠ h : ℝ in 𝓝[>] 0, x + h * a ∈ D :=
    (tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) x a).eventually (hD.eventually_mem hx)
  filter_upwards [self_mem_nhdsWithin, hx'] with h (hh : 0 < h) hxh
  rw [ENNReal.ofReal_div_of_pos hh]
  apply ENNReal.div_le_div_right
  rw [← StieltjesFunction.measure_Ioc, measure_cdf]
  refine measure_mono fun y hy ↦ ⟨?_, fun hy' ↦ hy.1.not_ge ((hf x hx y).1 hy')⟩
  have hz : !₂[x + h * a, y - h * b] ∈ A := (hf _ hxh _).2 (sub_le_iff_le_add.mpr hy.2)
  have hu : ‖!₂[h * a, -(h * b)]‖ ≤ h := by
    rw [← sq_le_sq₀ (norm_nonneg _) hh.le, EuclideanSpace.norm_sq_fin_two]
    have hn : (h * a) ^ 2 + (-(h * b)) ^ 2 = h ^ 2 := by linear_combination h ^ 2 * hab
    exact hn.le
  convert sub_mem_cthickening hz (mem_closedBall_zero_iff.2 hu) using 1
  ext i
  fin_cases i <;> simp

/-- The lower Gaussian Minkowski content above an open horizontal domain dominates the
Gaussian graph integral there. Only the vertical sections inside the domain are prescribed.
At points of nondifferentiability the integrand counts the horizontal projection. -/
theorem _root_.MeasurableSet.setLIntegral_le_liminf_stdGaussian_cthickening_sdiff
    (hA : MeasurableSet A) (hD : IsOpen D) (hf : ∀ x ∈ D, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x) :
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
    have hp := measurePreserving_toLp_prod_gaussianReal.measurable
    exact (measurable_gaussianPDF _ _).mul (measurable_measure_prodMk_left (hp (hm h)))
  have heq (h : ℝ) : stdGaussian _ (B h) / ENNReal.ofReal h =
      ∫⁻ x, F h x / ENNReal.ofReal h := by
    rw [(hm h).stdGaussian_fin_two_eq_lintegral, div_eq_mul_inv, ← lintegral_mul_const _ (hmF h)]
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

variable {w d : ℝ} {S S₁ S₂ : Set ℝ}

/-- If the closure of `A` contains the heights `S` over `t`, and `I` lies within distance `h` of
`t`, then every set `T` containing the part of the closed `h`-neighborhood over `I` has Gaussian
mass at least that of `I ×ˢ S`. -/
private theorem side_mass_le {t h : ℝ} {I : Set ℝ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hside : ∀ y ∈ S, !₂[t, y] ∈ closure A) (hI : ∀ x ∈ I, |x - t| ≤ h)
    (hT : ∀ z ∈ cthickening h A, z 0 ∈ I → z ∈ T) :
    gaussianReal 0 1 I * gaussianReal 0 1 S ≤ stdGaussian _ T := by
  have hp := measurePreserving_toLp_prod_gaussianReal
  rw [← Measure.prod_prod]
  refine (measure_mono ?_).trans (hp.measure_preimage_le T)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine hT !₂[x, y] ?_ (by simpa using hx)
  rw [← cthickening_closure]
  refine mem_cthickening_of_dist_le !₂[x, y] _ _ _ (hside y hy) ?_
  rw [dist_eq_norm, ← WithLp.toLp_sub, Matrix.cons_sub_cons, Matrix.cons_sub_cons,
    Matrix.empty_sub_empty, sub_self, EuclideanSpace.norm_toLp_vec2_zero]
  exact hI x hx

private theorem interior_add_side_mass_le (hw : 0 ≤ w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hright : ∀ y ∈ S₁, !₂[w, y] ∈ closure A) (hleft : ∀ y ∈ S₂, !₂[-w, y] ∈ closure A)
    (h : ℝ) :
    stdGaussian _ ((cthickening h A \ A) ∩ {z | z 0 ∈ Ioo (-w) w}) +
        gaussianReal 0 1 (Ioc w (w + h)) * (gaussianReal 0 1 S₁ + gaussianReal 0 1 S₂) ≤
      stdGaussian _ (cthickening h A \ A) := by
  have hU : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo (-w) w} :=
    measurableSet_Ioo.preimage (by fun_prop)
  have hV : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioi w} :=
    measurableSet_Ioi.preimage (by fun_prop)
  rw [← measure_inter_add_sdiff (cthickening h A \ A) hU,
    ← measure_inter_add_sdiff ((cthickening h A \ A) \ _) hV, mul_add]
  gcongr
  · refine side_mass_le hright (fun x hx ↦ abs_le.2 ⟨?_, ?_⟩) fun z hz hzI ↦
      ⟨⟨⟨hz, fun hzA ↦ ?_⟩, fun hzU ↦ ?_⟩, hzI.1⟩
    · linarith [hx.1, hx.2]
    · linarith [hx.2]
    · exact (hzI.1.trans_le (le_abs_self _)).not_ge (hstrip z hzA)
    · exact hzU.2.not_gt hzI.1
  · rw [← Measure.measure_preimage_neg (gaussianReal 0 1) (Ioc w (w + h))]
    refine side_mass_le hleft (fun x hx ↦ abs_le.2 ⟨?_, ?_⟩) fun z hz hzI ↦
      ⟨⟨⟨hz, fun hzA ↦ ?_⟩, fun hzU ↦ ?_⟩, fun hzV ↦ ?_⟩
    · linarith [hx.2]
    · linarith [hx.1, hx.2]
    · exact (hzI.1.trans_le (neg_le_abs _)).not_ge (hstrip z hzA)
    · linarith [hzU.1, hzI.1]
    · linarith [mem_Ioi.1 hzV, hzI.1]

/-- For a hypograph in a strip of half-width `w`, the Gaussian graph integral over the open
strip plus the contributions of the two vertical sides is at most the lower outer Gaussian
Minkowski content. The closure may contain different sets of heights, `S₁` on the right side
and `S₂` on the left side. Neither set has to be measurable. Taking both empty covers profiles
tending to minus infinity at both ends. -/
theorem _root_.MeasurableSet.setLIntegral_add_le_liminf_stdGaussian_cthickening_sdiff
    (hA : MeasurableSet A) (hw : 0 ≤ w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x)
    (hright : ∀ y ∈ S₁, !₂[w, y] ∈ closure A) (hleft : ∀ y ∈ S₂, !₂[-w, y] ∈ closure A) :
    (∫⁻ x in Ioo (-w) w, ENNReal.ofReal (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
        √(1 + deriv f x ^ 2))) +
      ENNReal.ofReal (gaussianPDFReal 0 1 w) * (gaussianReal 0 1 S₁ + gaussianReal 0 1 S₂) ≤
      liminf (fun h : ℝ ↦ stdGaussian _ (cthickening h A \ A) / ENNReal.ofReal h) (𝓝[>] 0) := by
  have ht : Tendsto (fun h ↦ gaussianReal 0 1 (Ioc w (w + h)) / ENNReal.ofReal h) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (gaussianPDFReal 0 1 w))) := by
    refine (ENNReal.tendsto_ofReal
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).tendsto_slope_zero_right).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [smul_eq_mul, ← div_eq_inv_mul, ENNReal.ofReal_div_of_pos hh,
      ← StieltjesFunction.measure_Ioc, measure_cdf]
  have hs := ENNReal.Tendsto.mul_const (b := gaussianReal 0 1 S₁ + gaussianReal 0 1 S₂) ht
    (.inr (by finiteness))
  rw [← hs.liminf_eq]
  refine (add_le_add_left (hA.setLIntegral_le_liminf_stdGaussian_cthickening_sdiff
    isOpen_Ioo hf) _).trans ((ENNReal.le_liminf_add _ _).trans
      (liminf_le_liminf (.of_forall fun h ↦ ?_)))
  rw [Pi.add_apply, ← ENNReal.mul_div_right_comm, ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (interior_add_side_mass_le hw hstrip hright hleft h) _

/-- Let the outer Gaussian content `d` of a hypograph in a strip of half-width `w` exist as a
finite limit. Then the Gaussian graph density is integrable on the open strip, even at unbounded
slopes, and its integral plus the contributions of the two vertical sides is at most `d`. The
closure may contain different sets of heights, `S₁` on the right side and `S₂` on the left side.
Taking both empty covers profiles tending to minus infinity at both ends. -/
theorem _root_.MeasurableSet.integrableOn_and_setIntegral_add_le_of_tendsto_stdGaussian_cthickening
    (hA : MeasurableSet A) (hw : 0 ≤ w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x)
    (hright : ∀ y ∈ S₁, !₂[w, y] ∈ closure A) (hleft : ∀ y ∈ S₂, !₂[-w, y] ∈ closure A)
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian _).real (cthickening h A) - (stdGaussian _).real A) / h)
      (𝓝[>] 0) (𝓝 d)) :
    IntegrableOn (fun x ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      √(1 + deriv f x ^ 2)) (Ioo (-w) w) ∧
    (∫ x in Ioo (-w) w, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      √(1 + deriv f x ^ 2)) + gaussianPDFReal 0 1 w *
        ((gaussianReal 0 1).real S₁ + (gaussianReal 0 1).real S₂) ≤ d := by
  have hd0 : 0 ≤ d := by
    refine ge_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_nonneg (sub_nonneg.2 (measureReal_mono (self_subset_cthickening A))) hh.le
  have hlim : liminf (fun h : ℝ ↦ stdGaussian _ (cthickening h A \ A) / ENNReal.ofReal h)
      (𝓝[>] 0) = ENNReal.ofReal d := by
    refine ((ENNReal.tendsto_ofReal hd).congr' ?_).liminf_eq
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [ENNReal.ofReal_div_of_pos hh, ← measureReal_sdiff (self_subset_cthickening A) hA,
      ofReal_measureReal]
  have hl := hA.setLIntegral_add_le_liminf_stdGaussian_cthickening_sdiff hw hstrip hf hright hleft
  have hφ := gaussianPDFReal_nonneg 0 1 w
  rw [hlim, ← ofReal_measureReal (s := S₁), ← ofReal_measureReal (s := S₂),
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ← ENNReal.ofReal_mul hφ] at hl
  have hpos := sub_nonneg.2 ((ENNReal.ofReal_le_ofReal_iff hd0).1 (le_add_self.trans hl))
  replace hl := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hl
  rw [← ENNReal.ofReal_sub _ (by positivity)] at hl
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
  rw [← le_sub_iff_add_le]
  exact integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le hg.aestronglyMeasurable hn
    Subset.rfl hpos hl

/-- The full graph integral of an even profile is twice its half-boundary integral. -/
theorem setIntegral_eq_two_mul_boundaryIntegral (hw : 0 ≤ w)
    (heven : ∀ x ∈ Ioo (-w) w, f (-x) = f x) :
    (∫ x in Ioo (-w) w, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) *
      √(1 + deriv f x ^ 2)) = 2 * boundaryIntegral w f 0 := by
  rw [setIntegral_Ioo_eq_two_smul_of_even hw, smul_eq_mul, boundaryIntegral_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [gaussianPDFReal_zero_neg, heven x hx,
    deriv_neg_eq_neg_of_eventually_even ((isOpen_Ioo.eventually_mem hx).mono heven), neg_sq]

/-- For an even profile, twice `boundaryIntegral w f 0` plus `2 φ(w) γ(S)` for the two vertical
sides is at most the outer Gaussian content `d`, the right derivative at zero of the mass of the
closed neighborhoods. Here `φ` is the standard normal density, `γ` is the standard normal law and
the closure contains the heights `S` on both sides. No differentiability or endpoint limits of the
profile are assumed. -/
theorem _root_.MeasurableSet.two_mul_boundaryIntegral_add_le_of_tendsto_stdGaussian_cthickening
    (hA : MeasurableSet A) (hw : 0 ≤ w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x)
    (heven : ∀ x ∈ Ioo (-w) w, f (-x) = f x)
    (hside : ∀ y ∈ S, ∀ t : ℝ, |t| = w → !₂[t, y] ∈ closure A)
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian _).real (cthickening h A) - (stdGaussian _).real A) / h)
      (𝓝[>] 0) (𝓝 d)) :
    2 * boundaryIntegral w f 0 + 2 * gaussianPDFReal 0 1 w * (gaussianReal 0 1).real S ≤ d := by
  obtain ⟨-, hle⟩ := hA.integrableOn_and_setIntegral_add_le_of_tendsto_stdGaussian_cthickening
    hw hstrip hf (fun y hy ↦ hside y hy w (abs_of_nonneg hw))
    (fun y hy ↦ hside y hy (-w) (by rw [abs_neg, abs_of_nonneg hw])) hd
  rw [setIntegral_eq_two_mul_boundaryIntegral hw heven] at hle
  linarith

/-- At every height whose Gaussian distribution function is strictly below the limiting
section mass, the closure contains points on both vertical sides. -/
private theorem mem_closure_side_of_cdf_lt {y c : ℝ} (hw : 0 < w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ z, !₂[x, z] ∈ A ↔ z ≤ f x)
    (heven : ∀ x ∈ Ioo (-w) w, f (-x) = f x)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hy : cdf (gaussianReal 0 1) y < c) :
    !₂[w, y] ∈ closure A ∧ !₂[-w, y] ∈ closure A := by
  have he : ∀ᶠ x in 𝓝[<] w, !₂[x, y] ∈ A ∧ !₂[-x, y] ∈ A := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_self hw), hlim.eventually_const_lt hy] with x hx h
    have hx' : -x ∈ Ioo (-w) w := ⟨neg_lt_neg hx.2, neg_lt.1 hx.1⟩
    rw [hf x hx y, hf (-x) hx' y, heven x hx, and_self]
    exact ((strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 h).le
  have hp : Continuous fun x : ℝ ↦ (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  exact ⟨mem_closure_of_tendsto (hp.continuousWithinAt) (he.mono fun _ h ↦ h.1),
    mem_closure_of_tendsto ((hp.comp continuous_neg).continuousWithinAt) (he.mono fun _ h ↦ h.2)⟩

/-- **Gaussian lower Minkowski content with limiting side mass.** For an even hypograph in
a strip of half-width `w`, the lower growth rate of its open neighborhoods is at least twice
the half-boundary integral plus `2 φ(w) c`, where `c` is the limiting Gaussian mass of a
vertical section. The endpoint sections themselves need not belong to the set. This also
covers `c = 0`, when the profile tends to minus infinity at the sides. -/
theorem _root_.MeasurableSet.two_mul_boundaryIntegral_add_le_liminf_stdGaussian_thickening_sdiff
    (hA : MeasurableSet A) (hw : 0 < w) (hstrip : ∀ z ∈ A, |z 0| ≤ w)
    (hf : ∀ x ∈ Ioo (-w) w, ∀ y, !₂[x, y] ∈ A ↔ y ≤ f x)
    (heven : ∀ x ∈ Ioo (-w) w, f (-x) = f x) {c : ℝ}
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c)) :
    ENNReal.ofReal (2 * (boundaryIntegral w f 0 + c * gaussianPDFReal 0 1 w)) ≤
      liminf (fun h : ℝ ↦ stdGaussian _ (thickening h A \ A) / ENNReal.ofReal h) (𝓝[>] 0) := by
  have hc : c ≤ 1 := le_of_tendsto hlim (.of_forall fun _ ↦ cdf_le_one _ _)
  have ht : Continuous fun b : ℝ ↦
      ENNReal.ofReal (2 * (boundaryIntegral w f 0 + b * gaussianPDFReal 0 1 w)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun b : ℝ ↦
      2 * (boundaryIntegral w f 0 + b * gaussianPDFReal 0 1 w))
  rw [← Measure.liminf_cthickening_sdiff_div_eq_liminf_thickening_sdiff_div]
  refine le_of_tendsto (ht.continuousWithinAt (x := c) (s := Iio c)) ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : b < c)
  let S := {y | cdf (gaussianReal 0 1) y ≤ b}
  have hside (y) (hy : y ∈ S) :=
    mem_closure_side_of_cdf_lt hw hf heven hlim (lt_of_le_of_lt hy hb)
  refine le_trans ?_ (hA.setLIntegral_add_le_liminf_stdGaussian_cthickening_sdiff hw.le
    hstrip hf (fun y hy ↦ (hside y hy).1) (fun y hy ↦ (hside y hy).2))
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hm : gaussianReal 0 1 S = ENNReal.ofReal b :=
    Measure.cdf_sublevel_measure _ b (hb.trans_le hc)
  rw [mul_add, ← setIntegral_eq_two_mul_boundaryIntegral hw.le heven, hm]
  refine ENNReal.ofReal_add_le.trans (add_le_add
    TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal ?_)
  rw [two_mul, mul_add, mul_comm b]
  exact ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)])

end TauCeti.Probability.GaussianPlanar
