/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension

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

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (sets of finite perimeter in one variable).
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal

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

end TauCeti.Real
