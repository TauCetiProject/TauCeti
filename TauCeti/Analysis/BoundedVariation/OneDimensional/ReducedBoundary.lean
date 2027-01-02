/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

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
* `TauCeti.Real.finite_reducedBoundary`, `TauCeti.Real.finite_reducedBoundary_inter`: the reduced
  boundary of a set of finite perimeter in `Ω` is finite, and that of any set has finitely many
  points in each compact subset of `Ω`.
* `TauCeti.Real.integral_deriv_mul_indicator_eq_finsum`: the Gauss–Green formula on the line,
  `∫_s φ' = ∑_{x ∈ ∂*s} φ x ν_s x`, a finite sum for each test function `φ`.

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

/-- **A set of finite perimeter on the line has finitely many reduced boundary points.** If
`s ⊆ ℝ` has finite perimeter in the open set `Ω`, then its reduced boundary in `Ω` is finite. -/
theorem finite_reducedBoundary (hP : perimeter volume Ω s ≠ ∞) :
    (reducedBoundary volume Ω s).Finite := by
  have h := ne_top_of_le_ne_top hP euclideanHausdorffMeasure_reducedBoundary_le_perimeter
  rw [Module.finrank_self, euclideanHausdorffMeasure_zero_apply] at h
  simpa using h

/-- **The reduced boundary of a set on the line is locally finite.** For every `s ⊆ ℝ`, a compact
subset `K` of the open set `Ω` contains only finitely many reduced boundary points of `s` in
`Ω`. -/
theorem finite_reducedBoundary_inter {K : Set ℝ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    (reducedBoundary volume Ω s ∩ K).Finite := by
  have h := (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (s := s) hK hKΩ).ne
  rw [Module.finrank_self, euclideanHausdorffMeasure_zero_apply] at h
  simpa using h

/-- **The Gauss–Green formula on the line.** Let `s ⊆ ℝ` be null-measurable on the open set `Ω`
and of locally finite perimeter in `Ω`. For a `C¹` function `φ` with compact support in `Ω`, the
integral of `φ'` over `s` is the sum `∑_{x ∈ ∂*s} φ x ν_s x` over the reduced boundary, which has
finitely many points in the support of `φ` (`TauCeti.Real.finite_reducedBoundary_inter`). The
outer normal `ν_s x` is `1` or `-1` there (`TauCeti.norm_outerNormal`). -/
theorem integral_deriv_mul_indicator_eq_finsum (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ x, deriv φ x * s.indicator 1 x =
      ∑ᶠ x ∈ reducedBoundary volume Ω s, φ x * outerNormal volume Ω s x := by
  obtain ⟨F, hF⟩ := (finite_reducedBoundary_inter (s := s) hc.isCompact hsupp).exists_finset_coe
  have hzero (x : ℝ) (hx : x ∉ tsupport φ) : φ x * outerNormal volume Ω s x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hsum : ∑ᶠ x ∈ reducedBoundary volume Ω s, φ x * outerNormal volume Ω s x =
      ∑ x ∈ F, φ x * outerNormal volume Ω s x :=
    finsum_mem_eq_sum_of_subset _
      (fun x hx ↦ hF ▸ ⟨hx.1, not_imp_comm.1 (hzero x) hx.2⟩) (hF ▸ inter_subset_left)
  have hGG := integral_fderiv_apply_mul_indicator_eq_setIntegral_mul_inner_outerNormal
    (locallyIntegrableOn_indicator_const hs 1) (by simpa only [perimeter_def] using hfin)
    hφ hc hsupp 1
  have hin (x : ℝ) : ⟪outerNormal volume Ω s x, (1 : ℝ)⟫ = outerNormal volume Ω s x := by simp
  simp only [fderiv_apply_one_eq_deriv, hin] at hGG
  rw [hGG, hsum, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_reducedBoundary
    inter_subset_left fun x hx ↦ hzero x fun h ↦ hx.2 ⟨hx.1, h⟩, ← hF, setIntegral_finset]
  · simp [Measure.real]
  · rw [← biUnion_of_singleton (F : Set ℝ)]
    exact (integrableOn_finite_biUnion F.finite_toSet).2 fun x _ ↦
      integrableOn_singleton (hx := by simp)

end TauCeti.Real
