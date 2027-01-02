/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Perimeter
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Analysis.InnerProductSpace.Thickening
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Comparing Gaussian neighborhood growth by parallel sections

Replace each transverse section of a set by a half-line. If enlarging each half-line
gives no more Gaussian mass than enlarging the corresponding section, the same comparison
holds for the whole planar hypograph and the original set. Indeed, the vertical section
of the enlarged hypograph is a union of half-lines. Each one separately has mass bounded
by that of the corresponding section of the enlarged set, so the bound survives the union.

For an even profile of the same mass as the original set, this gives a lower bound on
the original outer Gaussian Minkowski content by the graph and both vertical sides.
The comparison uses only small positive radii and requires no regularity of the planar
neighborhood mass. The section hypothesis is the half-space enlargement inequality
applied in the orthogonal complement.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric Real
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti.Probability.GaussianPlanar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] {ν : E} {C : Set E}
  {A : Set (EuclideanSpace ℝ (Fin 2))} {D : Set ℝ} {f : ℝ → ℝ} {r : ℝ}

/-- Each point above `x` in the enlarged hypograph gives a lower bound on the Gaussian
mass of the enlarged section at `x`. -/
private theorem ofReal_cdf_le_of_mem_thickening (hν : ‖ν‖ = 1)
    (hA : ∀ z ∈ A, z 0 ∈ D ∧ z 1 ≤ f (z 0))
    (hsec : ∀ b ∈ Ioc 0 r, ∀ t ∈ D, ENNReal.ofReal (cdf (gaussianReal 0 1) (f t + b)) ≤
      stdGaussian (ℝ ∙ ν)ᗮ (thickening b {u | t • ν + (u : E) ∈ C}))
    {x y : ℝ} (hy : !₂[x, y] ∈ thickening r A) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) y) ≤
      stdGaussian (ℝ ∙ ν)ᗮ {u | x • ν + (u : E) ∈ thickening r C} := by
  obtain ⟨z, hz, hd⟩ := mem_thickening_iff.mp hy
  have hr := dist_nonneg.trans_lt hd
  have hs := (sq_lt_sq₀ dist_nonneg hr.le).2 hd
  rw [dist_eq_norm, EuclideanSpace.norm_sq_fin_two] at hs
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  let b := √(r ^ 2 - (x - z 0) ^ 2)
  have hb : 0 < r ^ 2 - (x - z 0) ^ 2 := by nlinarith [sq_nonneg (y - z 1)]
  have hbr : b ≤ r := sqrt_le_iff.mpr ⟨hr.le, sub_le_self _ (sq_nonneg _)⟩
  have hzb : y - z 1 < b := lt_sqrt_of_sq_lt (by linarith)
  refine (ENNReal.ofReal_le_ofReal (monotone_cdf _ (show y ≤ f (z 0) + b by
    linarith [(hA z hz).2]))).trans ((hsec b ⟨sqrt_pos.2 hb, hbr⟩ _ (hA z hz).1).trans ?_)
  apply measure_mono
  have hmem : x • ν - z 0 • ν ∈ ℝ ∙ ν := by
    rw [← sub_smul]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  refine (ℝ ∙ ν).thickening_preimage_add_subset hmem ?_ C
  have hdist : dist (x • ν) (z 0 • ν) = |x - z 0| := by
    simp [dist_eq_norm, ← sub_smul, norm_smul, hν]
  rw [hdist, sq_abs, sq_sqrt hb.le, add_comm, sub_add_cancel, sqrt_sq hr.le]

variable [BorelSpace E]

/-- **Gaussian enlargement comparison by sections.** Suppose each half-line of height
`f t` over `D`, enlarged by any positive radius up to `r`, has mass at most that of the
equally enlarged transverse section of `C` at `t`. Then the open `r`-neighborhood of
any subset of the planar hypograph has mass at most that of the open `r`-neighborhood
of `C`. No measurability assumptions on the sets or on the profile are required. -/
theorem stdGaussian_thickening_le_of_section (hν : ‖ν‖ = 1)
    (hA : ∀ z ∈ A, z 0 ∈ D ∧ z 1 ≤ f (z 0))
    (hsec : ∀ b ∈ Ioc 0 r, ∀ t ∈ D, ENNReal.ofReal (cdf (gaussianReal 0 1) (f t + b)) ≤
      stdGaussian (ℝ ∙ ν)ᗮ (thickening b {u | t • ν + (u : E) ∈ C})) :
    stdGaussian _ (thickening r A) ≤ stdGaussian E (thickening r C) := by
  have hp := measurePreserving_toLp_prod_gaussianReal
  have hm : Measurable (fun p : ℝ × (ℝ ∙ ν)ᗮ ↦ p.1 • ν + (p.2 : E)) := by fun_prop
  have ha := (isOpen_thickening (δ := r) (E := A)).measurableSet
  have hc := (isOpen_thickening (δ := r) (E := C)).measurableSet
  rw [← hp.measure_preimage ha.nullMeasurableSet, ← map_smul_add_prod_stdGaussian hν,
    Measure.map_apply hm hc, Measure.prod_apply (hp.measurable ha), Measure.prod_apply (hm hc)]
  refine lintegral_mono fun x ↦ ?_
  let B := {u : (ℝ ∙ ν)ᗮ | x • ν + (u : E) ∈ thickening r C}
  let m := (stdGaussian (ℝ ∙ ν)ᗮ).real B
  by_cases hm1 : m < 1
  · have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have he : gaussianReal 0 1 {y | cdf (gaussianReal 0 1) y ≤ m} = stdGaussian (ℝ ∙ ν)ᗮ B := by
      rw [Measure.cdf_sublevel_measure _ _ hm1, ofReal_measureReal]
    refine le_trans (measure_mono ?_) he.le
    intro y hy
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
      (ofReal_cdf_le_of_mem_thickening hν hA hsec (x := x) (y := y) hy)
  · have hfull : 1 ≤ stdGaussian (ℝ ∙ ν)ᗮ B := by
      rw [← ofReal_measureReal, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt hm1)
    exact prob_le_one.trans hfull

/-- **Transfer of the Gaussian boundary bound.** Let the even planar hypograph have
the mass of `C`, and suppose its half-lines satisfy the enlargement comparison against
the transverse sections of `C` uniformly for all sufficiently small positive radii.
The right derivative of the mass of closed neighborhoods of `C` then dominates the
Gaussian graph integral and the two vertical contributions. The mass hypothesis is in
product coordinates, as in `Convex.exists_eq_strip_or_gaussianSectionMass_profile`. -/
theorem two_mul_boundaryIntegral_add_le_of_section (hν : ‖ν‖ = 1) {w c d : ℝ} (hw : 0 < w)
    (hA : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo (-w) w ∧ z 1 ≤ f (z 0)})
    (heven : ∀ x ∈ Ioo (-w) w, f (-x) = f x)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hm : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1} = (stdGaussian E).real C)
    (hsec : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ t ∈ Ioo (-w) w,
      ENNReal.ofReal (cdf (gaussianReal 0 1) (f t + b)) ≤
        stdGaussian (ℝ ∙ ν)ᗮ (thickening b {u | t • ν + (u : E) ∈ C}))
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian E).real (cthickening h C) - (stdGaussian E).real C) / h)
      (𝓝[>] 0) (𝓝 d)) :
    2 * (boundaryIntegral w f 0 + c * gaussianPDFReal 0 1 w) ≤ d := by
  let A := {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo (-w) w ∧ z 1 ≤ f (z 0)}
  have hmA : (stdGaussian _).real A = (stdGaussian E).real C := by
    rw [← measurePreserving_toLp_prod_gaussianReal.measureReal_preimage hA.nullMeasurableSet]
    simpa [preimage] using hm
  have hd0 : 0 ≤ d := by
    refine ge_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_nonneg (sub_nonneg.2 (measureReal_mono (self_subset_cthickening C))) hh.le
  apply (ENNReal.ofReal_le_ofReal_iff hd0).1
  refine (hA.two_mul_boundaryIntegral_add_le_lowerOuterMinkowskiContent_stdGaussian hw
    (fun z hz ↦ (abs_lt.2 hz.1).le) (fun x hx y ↦ by simp [hx.1, hx.2]) heven hlim).trans ?_
  rw [TauCeti.MeasureTheory.lowerOuterMinkowskiContent_def,
    ← (ENNReal.tendsto_ofReal hd).liminf_eq]
  obtain ⟨R, hR, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsec
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hle : stdGaussian _ (thickening r A) ≤ stdGaussian E (cthickening r C) :=
    (stdGaussian_thickening_le_of_section hν (D := Ioo (-w) w) (f := f) (fun _ hz ↦ hz)
      (fun b hb ↦ hsmall ⟨hb.1, hb.2.trans_lt hr.2⟩)).trans
        (measure_mono (thickening_subset_cthickening r C))
  rw [ENNReal.ofReal_div_of_pos hr.1, ← ofReal_measureReal (s := thickening r A \ A),
    measureReal_sdiff (self_subset_thickening hr.1 A) hA, hmA]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (sub_le_sub (ENNReal.toReal_mono (measure_ne_top _ _) hle) le_rfl)) _

end TauCeti.Probability.GaussianPlanar
