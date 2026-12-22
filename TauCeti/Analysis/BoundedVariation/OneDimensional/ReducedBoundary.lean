/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension

/-!
# The reduced boundary on the line

In dimension one the reduced boundary and the essential boundary agree. Let `s ⊆ ℝ` be
null-measurable with locally finite perimeter in an open set `Ω`. Then
`∂*s = ∂ᵉs ∩ Ω` (`TauCeti.Real.reducedBoundary_eq_essentialBoundary_inter`): the points of the
reduced boundary are the essential boundary points of `s` in `Ω`, and each carries a unit atom of
the perimeter measure `|Dχ_s|`. Null-measurability is only needed on `Ω`. Hence `|Dχ_s|` is
counting measure on `∂ᵉs ∩ Ω` (`TauCeti.Real.variationMeasure_eq_count_restrict`), that is, the
zero-dimensional Hausdorff measure on the reduced boundary
(`TauCeti.Real.variationMeasure_eq_comap_restrict_reducedBoundary`), the one-dimensional case of
`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`, which assumes dimension at least two.

The inclusion `∂*s ⊆ ∂ᵉs` needs neither measurability nor finiteness
(`TauCeti.Real.reducedBoundary_subset_essentialBoundary`). In higher dimensions the comparison is
`TauCeti.reducedBoundary_subset_essentialBoundary` together with
`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`, an equality only up to an `Hⁿ⁻¹`-null
set.

## Proof

The statements hold in every inner product space of dimension one, up to the factor `c` relating an
additive Haar measure to Lebesgue measure, and are proved in that generality in
`TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension`; on `ℝ` with Lebesgue measure
`c = 1`. If `s` does not have locally finite perimeter in `Ω`, the perimeter measure and the reduced
boundary are both trivial.

## Main results

* `TauCeti.Real.variationMeasure_preimage_eq_encard`: the perimeter measure of an open `U ⊆ Ω` is
  the number of essential boundary points in `U`.
* `TauCeti.Real.reducedBoundary_subset_essentialBoundary`: `∂*s ⊆ ∂ᵉs` on the line.
* `TauCeti.Real.variationMeasure_singleton_eq_one`: a point of `∂ᵉs ∩ Ω` is a unit atom of the
  perimeter measure.
* `TauCeti.Real.reducedBoundary_eq_essentialBoundary_inter`: `∂*s = ∂ᵉs ∩ Ω` for `s` of locally
  finite perimeter in `Ω`.
* `TauCeti.Real.variationMeasure_eq_count_restrict`: `|Dχ_s|` is counting measure on `∂ᵉs ∩ Ω`.
* `TauCeti.Real.variationMeasure_eq_comap_restrict_reducedBoundary`: `|Dχ_s| = H⁰ ⌊ ∂*s`, for every
  `s`.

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

/-- **On the line the reduced boundary lies in the essential boundary**, for every set `s` and
open set `Ω`. -/
theorem reducedBoundary_subset_essentialBoundary :
    reducedBoundary volume Ω s ⊆ essentialBoundary volume s :=
  reducedBoundary_subset_essentialBoundary_of_finrank_le_one (Module.finrank_self ℝ).le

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

/-- **Reduced and essential boundaries agree on the line.** For `s ⊆ ℝ` null-measurable and of
locally finite perimeter in the open set `Ω`, the reduced boundary of `s` in `Ω` is the set of its
essential boundary points in `Ω`. -/
theorem reducedBoundary_eq_essentialBoundary_inter (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    reducedBoundary volume Ω s = essentialBoundary volume s ∩ Ω :=
  reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one (Module.finrank_self ℝ).le hs hfin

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

/-- **De Giorgi's structure theorem on the line.** For `s ⊆ ℝ` and an open set `Ω`, the perimeter
measure `|Dχ_s|` of `s` in `Ω` is the zero-dimensional Euclidean Hausdorff measure `μHE[0]`,
counting measure, restricted to the reduced boundary of `s` and transported to the subtype `Ω`.
When `s` does not have locally finite perimeter in `Ω`, both sides vanish. -/
theorem variationMeasure_eq_comap_restrict_reducedBoundary :
    variationMeasure volume Ω (s.indicator 1) =
      ((μHE[0] : Measure ℝ).restrict (reducedBoundary volume Ω s)).comap ((↑) : Ω → ℝ) := by
  simpa only [Module.finrank_self, Nat.sub_self] using
    variationMeasure_eq_comap_restrict_reducedBoundary_of_finrank_le_one
      (Ω := Ω) (s := s) (Module.finrank_self ℝ).le

end TauCeti.Real
