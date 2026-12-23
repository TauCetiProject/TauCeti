/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The perimeter measure on the line

Let `s ⊆ ℝ` be null-measurable with locally finite perimeter in an open set `Ω`. Every essential
boundary point of `s` in `Ω` carries a unit atom of the perimeter measure `|Dχ_s|`
(`TauCeti.Real.variationMeasure_singleton_eq_one`), and `|Dχ_s|` is counting measure on
`∂ᵉs ∩ Ω` (`TauCeti.Real.variationMeasure_eq_count_restrict`). Null-measurability is only needed
on `Ω`.

These are the case `E = ℝ`, with Lebesgue measure, of the results of
`TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension`, which hold in every inner product
space of dimension one up to the factor `c` relating an additive Haar measure to Lebesgue measure;
on `ℝ` with Lebesgue measure `c = 1`. There the reduced boundary is `∂*s = ∂ᵉs ∩ Ω`
(`TauCeti.reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one`), and `|Dχ_s|` is the
zero-dimensional Hausdorff measure on it, the case `n = 1` of De Giorgi's theorem
`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`.

## Main results

* `TauCeti.Real.variationMeasure_preimage_eq_encard`: the perimeter measure of an open `U ⊆ Ω` is
  the number of essential boundary points in `U`.
* `TauCeti.Real.variationMeasure_singleton_eq_one`: a point of `∂ᵉs ∩ Ω` is a unit atom of the
  perimeter measure.
* `TauCeti.Real.variationMeasure_eq_count_restrict`: `|Dχ_s|` is counting measure on `∂ᵉs ∩ Ω`.
* `TauCeti.Real.finite_reducedBoundary`: a set of finite perimeter has finitely many reduced
  boundary points.
* `TauCeti.Real.integral_deriv_mul_indicator_eq_finsum`: the Gauss–Green formula on the line,
  `∫_s φ' = ∑_{x ∈ ∂*s} φ x ν_s x`, a finite sum. It is the one-dimensional formula that line
  sections of sets of finite perimeter in higher dimensions satisfy.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (sets of finite perimeter in one variable).
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal RealInnerProductSpace

namespace TauCeti.Real

variable {s : Set ℝ} {Ω : Opens ℝ} {x : ℝ}

/-- **The perimeter measure counts essential boundary points.** For `s` null-measurable and of
locally finite perimeter in `Ω`, the perimeter measure of `s` in `Ω` gives an open set `U ⊆ Ω`
the number of essential boundary points of `s` in `U`. -/
theorem variationMeasure_preimage_eq_encard (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    {U : Opens ℝ} (hU : U ≤ Ω) :
    variationMeasure volume Ω (s.indicator 1) ((↑) ⁻¹' (U : Set ℝ)) =
      (essentialBoundary volume s ∩ U).encard := by
  rw [variationMeasure_preimage_eq_mul_encard_of_finrank_eq_one (Module.finrank_self ℝ) hs hfin hU,
    Measure.addHaarScalarFactor_self, ENNReal.coe_one, one_mul]

/-- **Essential boundary points are unit atoms of the perimeter measure.** For `s` null-measurable
and of locally finite perimeter in `Ω` and `x ∈ ∂ᵉs ∩ Ω`, the perimeter measure `|Dχ_s|` of `{x}`
is `1`. -/
theorem variationMeasure_singleton_eq_one (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    (hx : x ∈ essentialBoundary volume s) (hxΩ : x ∈ Ω) :
    variationMeasure volume Ω (s.indicator 1) {⟨x, hxΩ⟩} = 1 := by
  rw [variationMeasure_singleton_of_finrank_eq_one (Module.finrank_self ℝ) hs hfin hx hxΩ,
    Measure.addHaarScalarFactor_self, ENNReal.coe_one]

/-- **The perimeter measure on the line is counting measure.** For `s ⊆ ℝ` null-measurable on
`Ω` and of locally finite perimeter in the open set `Ω`, the perimeter measure `|Dχ_s|` of `s` in
`Ω` is counting measure on the essential boundary points of `s` in `Ω`. -/
theorem variationMeasure_eq_count_restrict (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    variationMeasure volume Ω (s.indicator 1) =
      Measure.count.restrict (((↑) : Ω → ℝ) ⁻¹' essentialBoundary volume s) := by
  rw [variationMeasure_eq_smul_count_restrict_of_finrank_eq_one (Module.finrank_self ℝ) hs hfin,
    Measure.addHaarScalarFactor_self, one_smul]

/-- **A set of finite perimeter on the line has finitely many reduced boundary points.** For a
null-measurable `s ⊆ ℝ` of finite perimeter, the reduced boundary `∂*s = ∂ᵉs` is finite. -/
theorem finite_reducedBoundary (hs : NullMeasurableSet s) (hP : perimeter volume ⊤ s ≠ ∞) :
    (reducedBoundary volume ⊤ s).Finite := by
  rw [reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one (by simp)
    (by simpa using hs) fun _ _ _ ↦ ⟨⊤, by simp, hP⟩]
  exact finite_essentialBoundary_inter_of_perimeter_ne_top hs hP

/-- **The Gauss–Green formula on the line.** For a null-measurable `s ⊆ ℝ` of finite perimeter
and a compactly supported `C¹` function `φ`, the integral of `φ'` over `s` is the finite sum
`∑_{x ∈ ∂*s} φ x ν_s x` over the reduced boundary, where the outer normal `ν_s x` is `1` or `-1`
(`TauCeti.norm_outerNormal`). -/
theorem integral_deriv_mul_indicator_eq_finsum (hs : NullMeasurableSet s)
    (hP : perimeter volume ⊤ s ≠ ∞) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    ∫ x, deriv φ x * s.indicator 1 x =
      ∑ᶠ x ∈ reducedBoundary volume ⊤ s, φ x * outerNormal volume ⊤ s x := by
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      totalVariationOn volume U (s.indicator 1) ≠ ∞ :=
    fun _ _ _ ↦ ⟨⊤, by simp, by rwa [← perimeter_def]⟩
  have hu : LocallyIntegrableOn (s.indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    (LocallyIntegrable.indicator₀ (locallyIntegrable_const 1) hs).locallyIntegrableOn _
  have hF := finite_reducedBoundary hs hP
  have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal (⊤ : Opens ℝ).isOpen.measurableSet
  have htr (x : ℝ) : LinearMap.trace ℝ ℝ (fderiv ℝ φ x : ℝ →ₗ[ℝ] ℝ) = deriv φ x := by
    rw [← toSpanSingleton_deriv]
    have h : ((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ x) : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (deriv φ x) := by
      ext; simp
    rw [h, LinearMap.trace_smulRight, LinearMap.id_apply]
  have hgg := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin hφ hc
    (by simp)
  simp_rw [htr] at hgg
  rw [hgg, variationMeasure_eq_comap_restrict_reducedBoundary,
    ← hemb.integral_map (g := fun x => ⟪φ x, outerNormal volume ⊤ s x⟫), hemb.map_comap,
    Subtype.range_coe, Measure.restrict_restrict (⊤ : Opens ℝ).isOpen.measurableSet,
    inter_eq_right.2 reducedBoundary_subset, ← hF.coe_toFinset, setIntegral_finset,
    finsum_mem_coe_finset]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Measure.real, mul_comm]
  · obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hc
    refine Measure.integrableOn_of_bounded (M := C) ?_
      (hφ.continuous.measurable.inner measurable_outerNormal).aestronglyMeasurable ?_
    · simpa [euclideanHausdorffMeasure_zero_apply] using hF.encard_lt_top.ne
    · refine (ae_restrict_mem (by simpa using hF.measurableSet)).mono fun x hx ↦ ?_
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_outerNormal (hF.mem_toFinset.1 hx), mul_one]
      exact hC x

end TauCeti.Real
