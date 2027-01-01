/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.SInequality
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Probability.Distributions.Gaussian.Midpoint
import TauCeti.Probability.Distributions.Gaussian.Planar.Narrow
import TauCeti.Probability.Distributions.Gaussian.Planar.Neighborhood
import TauCeti.Probability.Distributions.Gaussian.Planar.Section
import TauCeti.Probability.Distributions.Gaussian.WideStrip

/-!
# From midpoint interpolation to Gaussian width times perimeter

The comparison with the strip of equal mass reduces to the midpoint case of Ehrhard's
inequality for closed convex sets in the ambient space. For wide sets Gaussian enlargement
already gives the bound. For narrow sets apply the planar comparison to the transverse
quantile profile. Enlargement of the sections transfers the contributions of the graph
and both vertical sides to the original set.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Theorems 2 and 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TauCeti.Probability
open TauCeti.Probability.GaussianPlanar
open scoped ENNReal Pointwise InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {C : Set E}

/-- **Gaussian width times perimeter from midpoint interpolation.** A closed symmetric
convex set has at least the centered inradius times outer Minkowski content of the strip
of equal mass. The inradius is the distance from zero to the complement. -/
theorem Convex.two_mul_mul_gaussianPDFReal_le_infDist_mul_derivWithin_of_midpoint
    (hC : Convex ℝ C) (hc : IsClosed C) (hsymm : ∀ x ∈ C, -x ∈ C)
    (hmid : ∀ ⦃A B : Set E⦄, Convex ℝ A → IsClosed A → Convex ℝ B → IsClosed B →
      ∀ ⦃a b : ℝ⦄, cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real A →
        cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real B →
        cdf (gaussianReal 0 1) ((a + b) / 2) ≤
          (stdGaussian E).real ((2 : ℝ)⁻¹ • A + (2 : ℝ)⁻¹ • B))
    {a : ℝ} (ha : 0 < a)
    (hm : (stdGaussian E).real C = 2 * cdf (gaussianReal 0 1) a - 1) :
    2 * a * gaussianPDFReal 0 1 a ≤ infDist (0 : E) Cᶜ *
      derivWithin (fun r ↦ (stdGaussian E).real (Metric.cthickening r C)) (Ici 0) 0 := by
  obtain ⟨_, hg, hd, _⟩ :=
    hC.infDist_mul_derivWithin_le_integral_of_measureReal_stdGaussian_eq hc hsymm ha hm
  obtain ⟨w, ν, haw, hgw, hν, _, hcases⟩ :=
    hC.exists_eq_strip_or_gaussianSectionMass_profile hc hsymm ha hm
  have hw := ha.trans_le haw
  rw [hg.unique hgw]
  rcases hcases with ⟨_, rfl, hstrip⟩ | ⟨f, hf, heven, hsec, hmass, hrad, hlim⟩
  · rw [hstrip.derivWithin (uniqueDiffWithinAt_Ici _)]
    exact le_of_eq (by ring)
  have ht := (hd.sub_const ((stdGaussian E).real C)).tendsto_div_nhdsGT_zero
    (by simp [cthickening_zero])
  rcases le_total (a ^ 2 + Real.log 4) (w ^ 2) with hwide | hnarrow
  · have hi := hC.gaussianIsoperimetricProfile_le_of_tendsto_cthickening_of_midpoint hmid ht
    rw [hm] at hi
    exact (two_mul_mul_gaussianPDFReal_lt_mul_gaussianIsoperimetricProfile ha hw.le hwide).le.trans
      (mul_le_mul_of_nonneg_left hi hw.le)
  have hconc := hC.concaveOn_of_cdf_eq_gaussianSectionMass_of_midpoint hmid hc
    (convex_Ioo _ _) hsec
  have hplanar := stripRadius_mul_gaussianPDFReal_le_of_sq_le hw.le hconc
    (fun x _ ↦ heven x) hlim (by rwa [hrad])
  rw [hrad] at hplanar
  have hA : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo (-w) w ∧ z 1 ≤ f (z 0)} :=
    (measurableSet_Ioo.preimage (by fun_prop)).inter (measurableSet_le (by fun_prop)
      (hf.comp (by fun_prop)))
  have hbound := two_mul_boundaryIntegral_add_le_of_section hν hw hA
    (fun x _ ↦ heven x) hlim hmass (by
      filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
      intro t ht
      let F := (ℝ ∙ ν)ᗮ
      have hslice := (hC.translate_preimage_right (t • ν)).linear_preimage F.subtype
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
      have he := hsec t ht
      rw [gaussianSectionMass_def] at he
      exact hslice.cdf_add_le_measureReal_stdGaussian_thickening_of_midpoint
        (fun _ _ hA hcA hB hcB _ _ ha hb ↦
          F.cdf_le_measureReal_stdGaussian_midpoint hmid hA hcA hB hcB ha hb)
        he.le hb) ht
  linarith only [mul_le_mul_of_nonneg_left hbound hw.le, hplanar]
