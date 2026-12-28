/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Strip
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Analysis.Convex.Measure.Section
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian masses of transverse sections

Split a standard Gaussian along a unit vector `ν` and its orthogonal complement.
The function `gaussianSectionMass ν C` gives the Gaussian mass in the complement
of each section of `C`. Integrating it against the standard normal recovers the mass
of `C`, and central symmetry of `C` makes the function even.

Suppose a closed convex set contains the centered ball of radius `w` and lies in
the strip with normal `ν` and half-width `w`. Unless it fills the strip, every section
over `(-w,w)` has mass strictly between zero and one. This is precisely the range
where its mass can be represented by a half-line with a finite endpoint.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {ν : E} {C : Set E} {w t : ℝ}

/-- The Gaussian mass in the orthogonal complement of `ν` of the section through `t • ν`.
For a unit vector this is the section at signed distance `t` from the origin. -/
noncomputable def gaussianSectionMass (ν : E) (C : Set E) (t : ℝ) : ℝ :=
  (stdGaussian (ℝ ∙ ν)ᗮ).real {y | t • ν + (y : E) ∈ C}

/-- The transverse section mass as a probability in the normal complement. -/
theorem gaussianSectionMass_def (ν : E) (C : Set E) (t : ℝ) :
    gaussianSectionMass ν C t =
      (stdGaussian (ℝ ∙ ν)ᗮ).real {y | t • ν + (y : E) ∈ C} := (rfl)

/-- Every transverse Gaussian section has nonnegative mass. -/
@[simp] theorem gaussianSectionMass_nonneg (ν : E) (C : Set E) (t : ℝ) :
    0 ≤ gaussianSectionMass ν C t := by
  rw [gaussianSectionMass_def]
  exact measureReal_nonneg

/-- Every transverse Gaussian section has mass at most one. -/
@[simp] theorem gaussianSectionMass_le_one (ν : E) (C : Set E) (t : ℝ) :
    gaussianSectionMass ν C t ≤ 1 := by
  rw [gaussianSectionMass_def]
  exact measureReal_le_one

/-- All sections of the empty set have mass zero. -/
@[simp] theorem gaussianSectionMass_empty (ν : E) (t : ℝ) :
    gaussianSectionMass ν ∅ t = 0 := by
  simp [gaussianSectionMass_def]

/-- All sections of the whole space have mass one. -/
@[simp] theorem gaussianSectionMass_univ (ν : E) (t : ℝ) :
    gaussianSectionMass ν univ t = 1 := by
  simp [gaussianSectionMass_def]

/-- Enlarging the set increases the Gaussian mass of each transverse section. -/
@[gcongr] theorem gaussianSectionMass_mono (ν : E) {C D : Set E} (h : C ⊆ D) (t : ℝ) :
    gaussianSectionMass ν C t ≤ gaussianSectionMass ν D t := by
  rw [gaussianSectionMass_def, gaussianSectionMass_def]
  exact measureReal_mono fun _ hy ↦ h hy

variable [BorelSpace E]

/-- Transverse Gaussian section masses of a Borel set are measurable in the base coordinate. -/
@[fun_prop]
theorem measurable_gaussianSectionMass (ν : E) (hC : MeasurableSet C) :
    Measurable (gaussianSectionMass ν C) := by
  have hs := hC.preimage (show Measurable (fun p : ℝ × (ℝ ∙ ν)ᗮ ↦ p.1 • ν + (p.2 : E))
    from by fun_prop)
  exact (measurable_measure_prodMk_left (ν := stdGaussian (ℝ ∙ ν)ᗮ) hs).ennreal_toReal

/-- Gaussian disintegration in the direction of a unit vector. -/
theorem measureReal_stdGaussian_eq_integral_gaussianSectionMass (hν : ‖ν‖ = 1)
    (hC : MeasurableSet C) :
    (stdGaussian E).real C = ∫ t, gaussianSectionMass ν C t ∂gaussianReal 0 1 := by
  have hm : Measurable (fun p : ℝ × (ℝ ∙ ν)ᗮ ↦ p.1 • ν + (p.2 : E)) := by fun_prop
  rw [← map_smul_add_prod_stdGaussian hν, measureReal_def, Measure.map_apply hm hC,
    Measure.prod_apply (hC.preimage hm), ← integral_toReal
      (measurable_measure_prodMk_left (hC.preimage hm)).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  simp only [gaussianSectionMass_def, measureReal_def, preimage, mem_ofPred_eq]

/-- Opposite sections of a centrally symmetric set have the same Gaussian mass. -/
theorem gaussianSectionMass_neg (ν : E) (hneg : ∀ x ∈ C, -x ∈ C) (t : ℝ) :
    gaussianSectionMass ν C (-t) = gaussianSectionMass ν C t := by
  have : (stdGaussian (ℝ ∙ ν)ᗮ).IsNegInvariant :=
    ⟨IsGaussian.map_neg_eq_self _ (by simp)⟩
  have hiff (x : E) : -x ∈ C ↔ x ∈ C :=
    ⟨fun h ↦ by simpa using hneg _ h, hneg x⟩
  rw [gaussianSectionMass_def, gaussianSectionMass_def, measureReal_def, measureReal_def,
    ← Measure.measure_preimage_neg]
  congr 2
  ext y
  simpa only [mem_preimage, mem_ofPred_eq, Submodule.coe_neg, neg_smul, neg_add] using
    hiff (t • ν + (y : E))

omit [BorelSpace E] in
/-- Sections outside an enclosing strip are empty and hence have mass zero. -/
theorem gaussianSectionMass_eq_zero_of_lt_abs (hν : ‖ν‖ = 1)
    (hsub : C ⊆ {x | |⟪x, ν⟫| ≤ w}) (ht : w < |t|) :
    gaussianSectionMass ν C t = 0 := by
  have hempty : {y : (ℝ ∙ ν)ᗮ | t • ν + (y : E) ∈ C} = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy ↦ ht.not_ge ?_
    have h := hsub hy
    simpa [inner_add_left, real_inner_smul_left, hν,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property] using h
  rw [gaussianSectionMass_def, hempty, measureReal_empty]

/-- A section through an interior point has positive Gaussian mass. -/
theorem gaussianSectionMass_pos_of_mem_interior {y : E} (hy : y ∈ (ℝ ∙ ν)ᗮ)
    (ht : t • ν + y ∈ interior C) : 0 < gaussianSectionMass ν C t := by
  rw [gaussianSectionMass_def, measureReal_pos_iff]
  have ho := (isOpen_interior (s := C)).preimage
    (show Continuous (fun y : (ℝ ∙ ν)ᗮ ↦ t • ν + (y : E)) from by fun_prop)
  exact (ho.measure_pos (stdGaussian (ℝ ∙ ν)ᗮ) ⟨⟨y, hy⟩, ht⟩).trans_le
    (measure_mono (preimage_mono interior_subset))

/-- For a closed set, a section has mass one precisely if the set contains
the entire translate of the orthogonal complement. -/
theorem _root_.IsClosed.gaussianSectionMass_eq_one_iff (hc : IsClosed C) :
    gaussianSectionMass ν C t = 1 ↔ ∀ y ∈ (ℝ ∙ ν)ᗮ, t • ν + y ∈ C := by
  have hs : IsClosed {y : (ℝ ∙ ν)ᗮ | t • ν + (y : E) ∈ C} :=
    hc.preimage (by fun_prop : Continuous (fun y : (ℝ ∙ ν)ᗮ ↦ t • ν + (y : E)))
  rw [gaussianSectionMass_def, measureReal_def, ENNReal.toReal_eq_one_iff,
    hs.measure_eq_one_iff_eq_univ, eq_univ_iff_forall]
  simp only [mem_ofPred_eq, Subtype.forall]

/-- Every section of a closed convex proper subset of a strip containing the
strip's normal segment has mass strictly less than one, even at the endpoints. -/
theorem _root_.Convex.gaussianSectionMass_lt_one (hC : Convex ℝ C)
    (hc : IsClosed C) (hν : ‖ν‖ = 1) (hsub : C ⊂ {x | |⟪x, ν⟫| ≤ w})
    (hseg : ∀ s : ℝ, |s| ≤ w → s • ν ∈ C) (t : ℝ) :
    gaussianSectionMass ν C t < 1 := by
  refine lt_of_le_of_ne (gaussianSectionMass_le_one ν C t) fun heq ↦ ?_
  exact hsub.ne (hC.eq_setOf_abs_inner_le_of_add_orthogonal_subset hc hν hsub.1 hseg
    (hc.gaussianSectionMass_eq_one_iff.1 heq))

/-- Between a centered ball and its tangent strip, a closed convex set distinct
from the strip has nondegenerate Gaussian section masses on the open base interval. -/
theorem _root_.Convex.gaussianSectionMass_mem_Ioo (hC : Convex ℝ C)
    (hc : IsClosed C) (hν : ‖ν‖ = 1) (hsub : C ⊂ {x | |⟪x, ν⟫| ≤ w})
    (hball : closedBall (0 : E) w ⊆ C) (ht : t ∈ Ioo (-w) w) :
    gaussianSectionMass ν C t ∈ Ioo 0 1 := by
  refine ⟨gaussianSectionMass_pos_of_mem_interior (Submodule.zero_mem _) ?_,
    hC.gaussianSectionMass_lt_one hc hν hsub (fun s hs ↦ hball ?_) t⟩
  · apply interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball
    simpa [mem_ball, norm_smul, hν, Real.norm_eq_abs] using abs_lt.mpr ht
  · simpa [mem_closedBall, norm_smul, hν, Real.norm_eq_abs] using hs

/-- For a closed convex set containing the origin, the transverse Gaussian mass is left
continuous at every positive coordinate, including a supporting face of positive mass. -/
theorem _root_.Convex.tendsto_gaussianSectionMass_nhdsLT (hC : Convex ℝ C)
    (hc : IsClosed C) (h0 : (0 : E) ∈ C) (ν : E) (hw : 0 < w) :
    Tendsto (gaussianSectionMass ν C) (𝓝[<] w) (𝓝 (gaussianSectionMass ν C w)) := by
  rw [funext (gaussianSectionMass_def ν C)]
  simp only [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (hC.tendsto_measure_preimage_smul_add_nhdsLT stdGaussian_absolutelyContinuous_volume
      hc h0 ν (ℝ ∙ ν)ᗮ.subtypeL hw)

end TauCeti.Probability
