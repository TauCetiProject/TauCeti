/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.FrontierCriterion
import TauCeti.Analysis.Sobolev.LipschitzDomain.EssentialBoundary
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The perimeter of a Lipschitz domain

Let `Ω` be a Lipschitz domain in a finite-dimensional real inner product space `F` of dimension `n`,
and write `Hⁿ⁻¹ = μHE[n - 1]` for the normalized `(n - 1)`-dimensional Euclidean Hausdorff measure.
The perimeter of `Ω`, the total variation of its indicator, is the Hausdorff measure of
its topological frontier:

`P(Ω; U) = Hⁿ⁻¹(frontier Ω ∩ U)` for every open `U`, and `P(Ω) = Hⁿ⁻¹(frontier Ω)`

(`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`,
`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier`). Neither boundedness nor a
uniform Lipschitz constant is assumed, and for unbounded `Ω` both sides may be infinite. So the
surface area of a Lipschitz domain, defined measure-theoretically as its perimeter, is the Hausdorff
area of its boundary. In every dimension `Hⁿ⁻¹`-almost every frontier point lies in the reduced
boundary (`Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`). The frontier has locally
finite `Hⁿ⁻¹`-measure (`Set.IsLipschitzDomain.euclideanHausdorffMeasure_frontier_inter_lt_top` in
`TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic`), so a Lipschitz domain with
bounded frontier has finite perimeter (`Set.IsLipschitzDomain.perimeter_lt_top`).

The proof combines three facts, as for convex sets in
`TauCeti.Analysis.BoundedVariation.SurfaceArea`.

* In a boundary chart the frontier is the graph of a Lipschitz function over a ball of the
  tangent space, so its `Hⁿ⁻¹`-measure is finite there
  (`Set.IsLipschitzChartWith.euclideanHausdorffMeasure_frontier_inter_le`). Federer's criterion
  then gives `Ω` locally finite perimeter.
* De Giorgi's theorem gives `P(Ω; U) = Hⁿ⁻¹(∂*Ω)` for the reduced boundary `∂*Ω` of `Ω` in `U`,
  and Federer's theorem says that `∂*Ω` and the part in `U` of the essential boundary `∂ᵉΩ`
  agree up to an `Hⁿ⁻¹`-null set.
* At a frontier point a chart places, in every small ball, a ball of a fixed proportion of the
  radius inside `Ω`; the same holds for the exterior `(closure Ω)ᶜ`, again a Lipschitz domain with
  the same frontier. So `Ω` has neither density zero nor density one there, and
  `∂ᵉΩ = frontier Ω` (`Set.IsLipschitzDomain.essentialBoundary_eq_frontier` in
  `TauCeti.Analysis.Sobolev.LipschitzDomain.EssentialBoundary`).

## Main results

* `Set.IsLipschitzDomain.exists_opens_totalVariationOn_indicator_ne_top`: a Lipschitz domain has
  locally finite perimeter.
* `Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`:
  `P(Ω; U) = Hⁿ⁻¹(frontier Ω ∩ U)`.
* `Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier`:
  `P(Ω) = Hⁿ⁻¹(frontier Ω)`.
* `Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`: up to an `Hⁿ⁻¹`-null set, the
  frontier is the reduced boundary, in every dimension.
* `Set.IsLipschitzDomain.setIntegral_frontier_eq_setIntegral_reducedBoundary`: an integral over the
  frontier is an integral over the reduced boundary.
* `Set.IsLipschitzDomain.ae_norm_outerNormal_eq_one`: the outer normal is a unit vector at
  `Hⁿ⁻¹`-almost every frontier point.
* `Set.IsLipschitzDomain.perimeter_lt_top`: a Lipschitz domain with bounded frontier has finite
  perimeter.

## References

* G. Anzellotti, M. Giaquinta, *BV functions and traces*, Rend. Sem. Mat. Univ. Padova **60**
  (1978), Proposition 3.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 15.9 and Theorem 16.2.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §5.8 and §5.11.
-/

public section

open MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Set.IsLipschitzDomain

section Perimeter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {Ω : Set F}

/-- **Lipschitz domains have locally finite perimeter.** Every compact set `K` lies in an open set
`V` in which a Lipschitz domain `Ω` has finite perimeter,
`totalVariationOn μ V (Ω.indicator 1) ≠ ∞`. -/
theorem exists_opens_totalVariationOn_indicator_ne_top (hΩ : Ω.IsLipschitzDomain E) {K : Set F}
    (hK : IsCompact K) :
    ∃ V : Opens F, K ⊆ (V : Set F) ∧ totalVariationOn μ V (Ω.indicator 1) ≠ ∞ := by
  simpa only [perimeter_def] using
    exists_perimeter_ne_top_of_euclideanHausdorffMeasure_frontier_inter_ne_top (Ω := ⊤)
      (fun L hL _ ↦ (hΩ.euclideanHausdorffMeasure_frontier_inter_lt_top hL).ne) hK
      (subset_univ K)

/-- **Almost every frontier point of a Lipschitz domain is a reduced-boundary point.** For every
open `U` the part in `U` of the frontier of a Lipschitz domain `Ω` and the reduced boundary of `Ω`
in `U` agree up to an `Hⁿ⁻¹`-null set. -/
theorem frontier_inter_ae_eq_reducedBoundary (hΩ : Ω.IsLipschitzDomain E)
    (U : Opens F) :
    (frontier Ω ∩ U : Set F) =ᵐ[μHE[finrank ℝ F - 1]] reducedBoundary μ U Ω := by
  simpa only [hΩ.essentialBoundary_eq_frontier] using
    essentialBoundary_inter_ae_eq_reducedBoundary
      (locallyIntegrableOn_indicator_const (μ := μ)
        hΩ.isOpen.measurableSet.nullMeasurableSet 1)
      fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK

/-- For the surface measure, the integral of any function over the frontier of a Lipschitz domain is
its integral over the reduced boundary. -/
theorem setIntegral_frontier_eq_setIntegral_reducedBoundary {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hΩ : Ω.IsLipschitzDomain E) (h : F → G) :
    ∫ x in frontier Ω, h x ∂μHE[finrank ℝ F - 1] =
      ∫ x in reducedBoundary μ ⊤ Ω, h x ∂μHE[finrank ℝ F - 1] :=
  setIntegral_congr_set (by simpa using hΩ.frontier_inter_ae_eq_reducedBoundary (μ := μ) ⊤)

/-- **The perimeter of a Lipschitz domain is the Hausdorff measure of its frontier.** A
Lipschitz domain `Ω` has `P(Ω; U) = Hⁿ⁻¹(frontier Ω ∩ U)` in every open set `U`. No
boundedness of `Ω` is needed. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_inter
    (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) :
    perimeter volume U Ω = μHE[finrank ℝ F - 1] (frontier Ω ∩ U) := by
  rw [perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
      (locallyIntegrableOn_indicator_const hΩ.isOpen.measurableSet.nullMeasurableSet 1)
      fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK,
    ← measure_congr (hΩ.frontier_inter_ae_eq_reducedBoundary U)]

/-- **The perimeter of a Lipschitz domain is the Hausdorff measure of its frontier.** A
Lipschitz domain `Ω` has `P(Ω) = Hⁿ⁻¹(frontier Ω)`: its surface area, defined as its
perimeter, is the Hausdorff area of its boundary. For unbounded `Ω` both sides may be infinite. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier (hΩ : Ω.IsLipschitzDomain E) :
    perimeter volume ⊤ Ω = μHE[finrank ℝ F - 1] (frontier Ω) := by
  simpa using hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier_inter ⊤

/-- **A Lipschitz domain with bounded frontier has finite perimeter**, with respect to every
additive Haar measure. This covers bounded domains and exterior domains. -/
theorem perimeter_lt_top (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded (frontier Ω)) :
    perimeter μ ⊤ Ω < ∞ := by
  refine (perimeter_le_mul_hausdorffMeasure_frontier_inter μ ⊤ Ω).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ?_)
  simpa using Measure.euclideanHausdorffMeasure_lt_top_iff.1
    (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb)

/-- **The outer normal of a Lipschitz domain is a unit vector almost everywhere on the frontier.**
For every open `U`, the outer normal of a Lipschitz domain `Ω` in `U` has norm one at
`Hⁿ⁻¹`-almost every point of `frontier Ω ∩ U`. -/
theorem ae_norm_outerNormal_eq_one (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω ∩ U),
      ‖outerNormal μ U Ω x‖ = 1 := by
  rw [Measure.restrict_congr_set (hΩ.frontier_inter_ae_eq_reducedBoundary (μ := μ) U)]
  exact ae_restrict_of_forall_mem measurableSet_reducedBoundary fun _ ↦ norm_outerNormal

/-- Taking the normal component preserves `Lᵖ` on the frontier of a Lipschitz domain. -/
theorem memLp_inner_outerNormal (hΩ : Ω.IsLipschitzDomain E) {w : F → F} {p : ℝ≥0∞}
    (hw : MemLp w p ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω))) :
    MemLp (fun x ↦ ⟪w x, outerNormal μ ⊤ Ω x⟫) p
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω)) := by
  have hν : ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω),
      ‖outerNormal μ ⊤ Ω x‖ = 1 := by
    simpa using hΩ.ae_norm_outerNormal_eq_one (μ := μ) ⊤
  have hν_top := memLp_top_of_bound measurable_outerNormal.aestronglyMeasurable 1
    (hν.mono fun _ ↦ Eq.le)
  exact (innerSL ℝ).memLp_of_bilin p hw hν_top

end Perimeter

end Set.IsLipschitzDomain
