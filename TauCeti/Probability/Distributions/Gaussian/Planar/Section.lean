/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Section
public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import TauCeti.Probability.Cdf.Hypograph
import TauCeti.Probability.Cdf

/-!
# An equal-mass planar profile for a symmetric convex set

Take a supporting strip at the centered inradius of a closed symmetric convex set of
Gaussian mass strictly between zero and one. Either the set is the strip itself, or
its transverse sections over the open base interval have the masses of half-lines
with finite endpoints. These endpoints give an even measurable profile whose planar
hypograph has the original Gaussian mass. Its initial `stripRadius` is the half-width
of the strip of equal mass.

The limiting vertical mass as the base coordinate approaches the right side equals
the actual mass of the terminal section. This identifies the side term in the planar
perimeter comparison even when the profile diverges to minus infinity.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : E} {C : Set E} {w a : ℝ}

/-- Replacing transverse sections by half-lines of equal probability preserves the total
mass. The vertical law is arbitrary and only almost-everywhere matching on the open
interval is required, even if the height is not measurable on plateaus of the cdf. -/
theorem measureReal_prod_gaussianReal_hypograph_eq_of_cdf_eq_gaussianSectionMass
    (hν : ‖ν‖ = 1) (hC : MeasurableSet C) (hsub : C ⊆ {x | |⟪x, ν⟫| ≤ w})
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {f : ℝ → ℝ}
    (hm : ∀ᵐ t ∂(gaussianReal 0 1).restrict (Ioo (-w) w),
      cdf ρ (f t) = gaussianSectionMass ν C t) :
    ((gaussianReal 0 1).prod ρ).real
      {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1} = (stdGaussian E).real C := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hρ := (monotone_cdf ρ).measurable
  have hg := measurable_gaussianSectionMass ν hC
  -- Outside a single null set, comparison of cdf values detects every upper bound.
  have hle : ∀ᵐ y ∂ρ, ∀ x, cdf ρ y ≤ cdf ρ x ↔ y ≤ x := by
    have hq : ∀ᵐ y ∂ρ, ∀ q : ℚ, ¬ ((q : ℝ) < y ∧ cdf ρ q = cdf ρ y) :=
      ae_all_iff.2 fun q ↦ ρ.ae_not_of_lt_of_cdf_eq q
    filter_upwards [hq] with y hy x
    refine ⟨fun h ↦ le_of_not_gt fun hxy ↦ ?_, fun h ↦ monotone_cdf ρ h⟩
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    exact hy q ⟨hqy, le_antisymm (monotone_cdf ρ hqy.le) (h.trans (monotone_cdf ρ hxq.le))⟩
  rw [measureReal_stdGaussian_eq_integral_gaussianSectionMass hν hC]
  calc
    _ = ((gaussianReal 0 1).prod (ρ.map (cdf ρ))).real
        {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ gaussianSectionMass ν C z.1} := by
      have hmap := Measure.map_prod_map (gaussianReal 0 1) ρ measurable_id hρ
      rw [Measure.map_id] at hmap
      have hs : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧
          z.2 ≤ gaussianSectionMass ν C z.1} :=
        (measurableSet_Ioo.preimage measurable_fst).inter
          (measurableSet_le measurable_snd (hg.comp measurable_fst))
      rw [hmap, map_measureReal_apply (measurable_id.prodMap hρ) hs]
      refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
      have hm' := (ae_restrict_iff' measurableSet_Ioo).1 hm
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm',
        Measure.quasiMeasurePreserving_snd.ae hle] with z hz hy
      simp only [mem_ofPred_eq, mem_preimage, Prod.map_fst, Prod.map_snd, id_eq]
      exact and_congr_right fun ht ↦ by rw [← hz ht, hy]
    _ = ∫ t in Ioo (-w) w, gaussianSectionMass ν C t ∂gaussianReal 0 1 := by
      rw [Measure.real_prod_hypograph _ _ measurableSet_Ioo hg.aemeasurable]
      refine integral_congr_ae (hm.mono fun t ht ↦ ?_)
      dsimp only
      rw [← ht, Measure.cdf_map ρ _ hρ.aemeasurable]
      conv_rhs => rw [cdf_eq_real]
      exact measureReal_congr (eventuallyEqSet_iff.2 (hle.mono fun y hy ↦ hy (f t)))
    _ = _ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        gaussianSectionMass_eq_zero_of_lt_abs hν hsub ?_
      exact lt_of_not_ge fun h ↦ ht (abs_le.mp h)

open GaussianPlanar

/-- **Reduction to a planar profile at the inradius.** For a closed symmetric convex
set having the mass of a strip of positive half-width `a`, take an enclosing strip at
the largest centered ball radius `w`. Either the set is that strip, with Gaussian
outer Minkowski content `2 φ(a)`, or it admits an even measurable height profile
matching every interior section. The planar hypograph has the same Gaussian mass,
its initial comparison radius is `a`, and the limiting vertical mass is the mass
of the terminal section. -/
theorem _root_.Convex.exists_eq_strip_or_gaussianSectionMass_profile
    (hC : Convex ℝ C) (hc : IsClosed C) (hneg : ∀ x ∈ C, -x ∈ C)
    (ha : 0 < a) (hm : (stdGaussian E).real C = 2 * cdf (gaussianReal 0 1) a - 1) :
    ∃ (w : ℝ) (ν : E), a ≤ w ∧ IsGreatest {r : ℝ | closedBall (0 : E) r ⊆ C} w ∧
      ‖ν‖ = 1 ∧ C ⊆ {x | |⟪x, ν⟫| ≤ w} ∧
      ((C = {x | |⟪x, ν⟫| ≤ w} ∧ w = a ∧
        HasDerivWithinAt (fun r ↦ (stdGaussian E).real (cthickening r C))
          (2 * gaussianPDFReal 0 1 a) (Ici 0) 0) ∨
      ∃ f : ℝ → ℝ, Measurable f ∧ Function.Even f ∧
        (∀ t ∈ Ioo (-w) w, cdf (gaussianReal 0 1) (f t) = gaussianSectionMass ν C t) ∧
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1} = (stdGaussian E).real C ∧
        stripRadius w f 0 = a ∧
        Tendsto (fun t ↦ cdf (gaussianReal 0 1) (f t)) (𝓝[<] w)
          (𝓝 (gaussianSectionMass ν C w))) := by
  have hproper : C ≠ univ := by
    rintro rfl
    rw [probReal_univ] at hm
    linarith [cdf_gaussianReal_lt_one 0 one_ne_zero a]
  let w := infDist (0 : E) Cᶜ
  have haw : a ≤ w :=
    hC.le_infDist_compl_of_two_mul_cdf_sub_one_le_measureReal_stdGaussian hneg hproper hm.ge
  have hw := ha.trans_le haw
  have h0 : (0 : E) ∈ C := ball_infDist_compl_subset (mem_ball_self hw)
  have hb : closedBall (0 : E) w ⊆ C :=
    (closedBall_infDist_compl_subset_closure h0).trans hc.closure_eq.subset
  have hg : IsGreatest {r : ℝ | closedBall (0 : E) r ⊆ C} w := by
    refine ⟨hb, fun r hr ↦ (le_infDist (nonempty_compl.mpr hproper)).2 fun y hy ↦ ?_⟩
    rw [dist_comm]
    exact le_of_not_gt fun h ↦ hy (hr (mem_closedBall.mpr h.le))
  obtain ⟨ν, hν, hs⟩ :=
    hC.exists_norm_eq_one_forall_abs_inner_le_infDist_compl ⟨0, h0⟩ hneg hproper
  have hsub : C ⊆ {x | |⟪x, ν⟫| ≤ w} := fun x hx ↦ hs x hx
  refine ⟨w, ν, haw, hg, hν, hsub, ?_⟩
  rcases Set.eq_or_ssubset_of_subset hsub with heq | hss
  · have hwa : w = a := by
      rw [heq, measureReal_stdGaussian_setOf_abs_inner_le hν hw.le] at hm
      exact (strictMono_cdf_gaussianReal 0 one_ne_zero).injective (by linarith)
    refine .inl ⟨heq, hwa, ?_⟩
    rw [heq, hwa]
    exact hasDerivWithinAt_measureReal_stdGaussian_cthickening_setOf_abs_inner_le hν ha.le
  let f := (gaussianReal 0 1).quantile ∘ gaussianSectionMass ν C
  have hf : Measurable f :=
    (Measure.measurable_quantile _).comp (measurable_gaussianSectionMass ν hc.measurableSet)
  have he : Function.Even f := fun t ↦
    congrArg (gaussianReal 0 1).quantile (gaussianSectionMass_neg ν hneg t)
  have hmatch (t : ℝ) (ht : t ∈ Ioo (-w) w) :
      cdf (gaussianReal 0 1) (f t) = gaussianSectionMass ν C t :=
    cdf_quantile_gaussianReal 0 one_ne_zero (hC.gaussianSectionMass_mem_Ioo hc hν hss hb ht)
  have hmass := measureReal_prod_gaussianReal_hypograph_eq_of_cdf_eq_gaussianSectionMass
    (ρ := gaussianReal 0 1) (f := f) hν hc.measurableSet hsub
    ((ae_restrict_mem measurableSet_Ioo).mono hmatch)
  refine .inr ⟨f, hf, he, hmatch, hmass, ?_, ?_⟩
  · exact stripRadius_zero_eq_of_measureReal_hypograph hw.le hf.aemeasurable
      (ae_of_all _ he) (hmass.trans hm)
  · exact (hC.tendsto_gaussianSectionMass_nhdsLT hc h0 ν hw).congr'
      ((eventually_mem_set.2 (Ioo_mem_nhdsLT (neg_lt_self hw))).mono fun t ht ↦ (hmatch t ht).symm)

end TauCeti.Probability
