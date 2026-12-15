/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.ParallelVolume
import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The surface area of a convex set

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 2`, and write
`Hⁿ⁻¹ = μHE[n - 1]` for the normalized `(n - 1)`-dimensional Euclidean Hausdorff measure. For a
convex set `K ⊆ E` with nonempty interior, bounded or not, the perimeter of `K` is the Hausdorff
measure of its topological frontier:

`P(K; Ω) = Hⁿ⁻¹(frontier K ∩ Ω)` for every open `Ω`, and `P(K) = Hⁿ⁻¹(frontier K)`

(`Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`,
`Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_two_le_finrank`). So the surface area of
a convex set, defined measure-theoretically as its perimeter, agrees with the Hausdorff area of its
boundary. For bounded `K` in any dimension, the global identity and the right derivative
`Hⁿ⁻¹(frontier K)` of the outer parallel volume `volume (K + t • closedBall 0 1)` at `t = 0` are
`Convex.perimeter_eq_euclideanHausdorffMeasure_frontier` and
`Convex.hasDerivWithinAt_volume_real_add_smul_closedBall`.

The nonempty interior is needed: a compact convex set `K` with empty interior lies in a
hyperplane, so it is null and has perimeter zero, while its frontier is `K` itself, which may have
positive `Hⁿ⁻¹`-measure, as for a segment in the plane. Its parallel volume then has right
derivative `2 Hⁿ⁻¹(K)` when its affine span has dimension `n - 1`
(`TauCeti.hasDerivWithinAt_volume_real_add_smul_closedBall_of_finrank_add_one_eq`).

The proof combines three facts. Convex sets have locally finite perimeter
(`Convex.exists_opens_totalVariationOn_indicator_ne_top`), so De Giorgi's theorem gives
`P(K; Ω) = Hⁿ⁻¹(∂*K)` for the reduced boundary `∂*K` of `K` in `Ω`
(`TauCeti.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary`), and Federer's theorem says that
`∂*K` and the part in `Ω` of the essential boundary `∂ᵉK` agree up to an `Hⁿ⁻¹`-null set
(`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`). Finally, `K` has neither density zero
nor density one at a point of its frontier, so `∂ᵉK = frontier K`
(`Convex.essentialBoundary_eq_frontier`).

The same identification turns De Giorgi's Gauss–Green formula into the divergence theorem of a
convex set with nonempty interior, `∫_K div φ = ∫_{frontier K ∩ Ω} ⟪φ, ν_K⟫ dHⁿ⁻¹` for `C¹` fields
`φ` with compact support in `Ω`, an integral over the topological frontier against Hausdorff
measure (`Convex.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`). Applied to a simplex,
whose outer normal is constant on each facet, this is the divergence theorem behind integration by
parts on the cells of a finite element mesh.

## Main results

* `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`:
  `P(K; Ω) = Hⁿ⁻¹(frontier K ∩ Ω)`.
* `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_two_le_finrank`:
  `P(K) = Hⁿ⁻¹(frontier K)`, with `K` bounded or not.
* `Convex.frontier_inter_ae_eq_reducedBoundary`: `Hⁿ⁻¹`-almost every frontier point is a
  reduced-boundary point.
* `Convex.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal`: the divergence theorem
  `∫_K div φ = ∫_{frontier K ∩ Ω} ⟪φ, ν_K⟫ dHⁿ⁻¹` for compactly supported `C¹` fields.
* `Convex.integrableOn_frontier_inter_inner_outerNormal`: the flux density `⟪φ, ν_K⟫` of a
  continuous compactly supported field is `Hⁿ⁻¹`-integrable on `frontier K ∩ Ω`.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 15.9 and Theorem 16.2.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §5.8.
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

namespace Convex

open TauCeti

/-- The indicator of a convex set is locally integrable, the integrability hypothesis of De Giorgi's
structure theorem. -/
private theorem locallyIntegrableOn_indicator (hK : Convex ℝ K) (Ω : Opens E) :
    LocallyIntegrableOn (K.indicator (1 : E → ℝ)) Ω volume :=
  locallyIntegrableOn_indicator_const
    ((hK.nullMeasurableSet volume).mono Measure.restrict_le_self) 1

/-- A convex set has locally finite perimeter in every open set, the finiteness hypothesis of De
Giorgi's structure theorem. -/
private theorem forall_isCompact_exists_totalVariationOn_ne_top (hK : Convex ℝ K) (Ω : Opens E)
    (C : Set E) (hC : IsCompact C) (_ : C ⊆ Ω) :
    ∃ U : Opens E, C ⊆ (U : Set E) ∧ totalVariationOn volume U (K.indicator 1) ≠ ∞ :=
  hK.exists_opens_totalVariationOn_indicator_ne_top hC.isBounded

/-- **The perimeter of a convex set is the Hausdorff measure of its frontier.** In dimension
`n ≥ 2`, a convex set `K` with nonempty interior has `P(K; Ω) = Hⁿ⁻¹(frontier K ∩ Ω)` in every
open set `Ω`. No boundedness of `K` is needed. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_inter (hn : 2 ≤ finrank ℝ E)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (Ω : Opens E) :
    perimeter volume Ω K = μHE[finrank ℝ E - 1] (frontier K ∩ Ω) := by
  have hu := locallyIntegrableOn_indicator hK Ω
  have hfin := forall_isCompact_exists_totalVariationOn_ne_top hK Ω
  rw [perimeter_eq_euclideanHausdorffMeasure_reducedBoundary hn hu hfin,
    ← measure_congr (essentialBoundary_inter_ae_eq_reducedBoundary hn hu hfin),
    hK.essentialBoundary_eq_frontier hKi]

/-- **Almost every frontier point of a convex set is a reduced-boundary point.** In dimension
`n ≥ 2`, for a convex set `K` with nonempty interior and every open `Ω`, the part in `Ω` of the
frontier of `K` and the reduced boundary of `K` in `Ω` agree up to an `Hⁿ⁻¹`-null set. -/
theorem frontier_inter_ae_eq_reducedBoundary (hn : 2 ≤ finrank ℝ E) (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) (Ω : Opens E) :
    (frontier K ∩ Ω : Set E) =ᵐ[μHE[finrank ℝ E - 1]] reducedBoundary volume Ω K := by
  simpa only [hK.essentialBoundary_eq_frontier hKi] using
    essentialBoundary_inter_ae_eq_reducedBoundary hn (locallyIntegrableOn_indicator hK Ω)
      (forall_isCompact_exists_totalVariationOn_ne_top hK Ω)

/-- **The divergence theorem on a convex set.** In dimension `n ≥ 2`, let `K` be a convex set with
nonempty interior. For every `C¹` vector field `φ` with compact support in an open set `Ω`,

`∫_K div φ = ∫_{frontier K ∩ Ω} ⟪φ, ν_K⟫ dHⁿ⁻¹`,

where `div φ = tr (Dφ)` and `ν_K` is the outer normal of `K` in `Ω`. No boundedness of `K` is
needed. -/
theorem setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal (hn : 2 ≤ finrank ℝ E)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (Ω : Opens E) {φ : E → E}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in K, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ x in frontier K ∩ Ω, ⟪φ x, outerNormal volume Ω K x⟫ ∂μHE[finrank ℝ E - 1] := by
  have hind : (fun x => LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * K.indicator 1 x) =
      K.indicator fun x => LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := by
    ext x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [← integral_indicator₀ (hK.nullMeasurableSet volume), ← hind,
    integral_trace_fderiv_mul_indicator_eq_setIntegral_inner_outerNormal hn
      (locallyIntegrableOn_indicator hK Ω) (forall_isCompact_exists_totalVariationOn_ne_top hK Ω)
      hφ hc hs,
    setIntegral_congr_set (hK.frontier_inter_ae_eq_reducedBoundary hn hKi Ω).symm]

/-- **The flux density is integrable on the frontier of a convex set.** In dimension `n ≥ 2`, let
`K` be a convex set with nonempty interior. For every continuous vector field `φ` with compact
support, the flux density `⟪φ, ν_K⟫` against the outer normal `ν_K` of `K` in an open set `Ω` is
`Hⁿ⁻¹`-integrable on `frontier K ∩ Ω`. No boundedness of `K` is needed. -/
theorem integrableOn_frontier_inter_inner_outerNormal (hn : 2 ≤ finrank ℝ E) (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) (Ω : Opens E) {φ : E → E} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    IntegrableOn (fun x => ⟪φ x, outerNormal volume Ω K x⟫) (frontier K ∩ Ω)
      μHE[finrank ℝ E - 1] := by
  -- The integrand vanishes off a ball `U` containing the support of `φ`, and the part of the
  -- frontier in `U` has finite measure, the perimeter of `K` in `U`.
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_ball 0
  let U : Opens E := ⟨ball 0 r, isOpen_ball⟩
  have hmeas : MeasurableSet (frontier K ∩ Ω) :=
    isClosed_frontier.measurableSet.inter Ω.isOpen.measurableSet
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := frontier K ∩ Ω ∩ U) ?_ hmeas fun x hx => ?_
  · refine Measure.integrableOn_of_bounded ?_
      (Measurable.inner hφ.measurable measurable_outerNormal).aestronglyMeasurable (M := M) ?_
    · refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_inter_left _ inter_subset_left))
      rw [← hK.perimeter_eq_euclideanHausdorffMeasure_frontier_inter hn hKi U]
      exact (hK.perimeter_lt_top_of_isBounded_opens isBounded_ball).ne
    · rw [ae_restrict_iff' (hmeas.inter U.isOpen.measurableSet)]
      filter_upwards [(hK.frontier_inter_ae_eq_reducedBoundary hn hKi Ω).mem_iff] with x hx hxs
      calc ‖⟪φ x, outerNormal volume Ω K x⟫‖ ≤ ‖φ x‖ * ‖outerNormal volume Ω K x‖ :=
            norm_inner_le_norm _ _
        _ = ‖φ x‖ := by rw [norm_outerNormal (hx.1 hxs.1), mul_one]
        _ ≤ M := hM x
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 ⟨hx.1, hr h⟩, inner_zero_left]

/-- **The perimeter of a convex set is the Hausdorff measure of its frontier.** In dimension
`n ≥ 2`, a convex set `K` with nonempty interior has `P(K) = Hⁿ⁻¹(frontier K)`: its surface area,
defined as its perimeter, is the Hausdorff area of its boundary. No boundedness of `K` is needed;
for unbounded `K` both sides may be infinite. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_of_two_le_finrank (hn : 2 ≤ finrank ℝ E)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) :
    perimeter volume ⊤ K = μHE[finrank ℝ E - 1] (frontier K) := by
  simpa using hK.perimeter_eq_euclideanHausdorffMeasure_frontier_inter hn hKi ⊤

end Convex
