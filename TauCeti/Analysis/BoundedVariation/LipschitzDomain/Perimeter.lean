/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.FrontierCriterion
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# The perimeter of a Lipschitz domain

Let `Ω` be a Lipschitz domain in a finite-dimensional real inner product space `F` of dimension
`n ≥ 2`, and write `Hⁿ⁻¹ = μHE[n - 1]` for the normalized `(n - 1)`-dimensional Euclidean
Hausdorff measure. The perimeter of `Ω`, the total variation of its indicator, is the Hausdorff
measure of its topological frontier:

`P(Ω; U) = Hⁿ⁻¹(frontier Ω ∩ U)` for every open `U`, and `P(Ω) = Hⁿ⁻¹(frontier Ω)`

(`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`,
`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier`). Neither boundedness nor
a uniform Lipschitz constant is assumed, and for unbounded `Ω` both sides may be infinite. So the
surface area of a Lipschitz domain, defined measure-theoretically as its perimeter, is the
Hausdorff area of its boundary, and `Hⁿ⁻¹`-almost every frontier point lies in the reduced
boundary (`Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`). The frontier has locally
finite `Hⁿ⁻¹`-measure (`Set.IsLipschitzDomain.euclideanHausdorffMeasure_frontier_inter_lt_top` in
`TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure`), so a bounded Lipschitz domain has
finite perimeter (`Set.IsLipschitzDomain.perimeter_lt_top`).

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
  `∂ᵉΩ = frontier Ω`. This holds against every additive Haar measure.

## Main results

* `Set.IsLipschitzDomain.essentialBoundary_eq_frontier`: the essential boundary of a Lipschitz
  domain is its frontier.
* `Set.IsLipschitzDomain.exists_opens_totalVariationOn_indicator_ne_top`: a Lipschitz domain has
  locally finite perimeter.
* `Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`:
  `P(Ω; U) = Hⁿ⁻¹(frontier Ω ∩ U)`.
* `Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier`:
  `P(Ω) = Hⁿ⁻¹(frontier Ω)`.
* `Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`: up to an `Hⁿ⁻¹`-null set, the
  frontier is the reduced boundary.
* `Set.IsLipschitzDomain.perimeter_lt_top`: a bounded Lipschitz domain has finite perimeter.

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
open scoped ENNReal NNReal Topology

namespace Set.IsLipschitzDomain

section EssentialBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {Ω : Set F} {x : F}

/-- A Lipschitz domain does not have density zero at a point of its frontier: a chart centred at
the point places, inside every small ball `ball x ρ`, a ball of radius `ρ / (2 (1 + K))` lying in
`Ω`, where `K` is the Lipschitz constant of the chart. -/
private theorem not_hasDensityAt_zero_of_mem_frontier (hΩ : Ω.IsLipschitzDomain E)
    (hx : x ∈ frontier Ω) : ¬HasDensityAt μ Ω x 0 := by
  obtain ⟨K, hK⟩ := isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.1 hΩ x hx
  obtain ⟨e, γ, h, r, hex, hcW⟩ := (Ω.isLipschitzDomainAtWith_iff K x).1 hK
  have hc := hcW.toIsLipschitzChart
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 (isOpen_normalCylinder (E := E) h r) 0
    (zero_mem_normalCylinder hc.height_pos hc.radius_pos)
  refine not_hasDensityAt_zero_of_eventually_exists_ball_subset (δ := (2 * (1 + K))⁻¹)
    (by positivity) ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ ⟨hρ, hρε⟩
  obtain ⟨y, hy⟩ := hc.exists_ball_subset_inter_ball (frontier_subset_closure hx) (s := ρ / 2)
    (by positivity) (by rw [hex]; exact (ball_subset_ball (by linarith)).trans hεC)
  exact ⟨y, by convert hy using 3 <;> field_simp⟩

/-- **The frontier of a Lipschitz domain lies in its essential boundary.** Against an additive Haar
measure, a Lipschitz domain has neither density zero nor density one at a point of its frontier. -/
theorem frontier_subset_essentialBoundary (hΩ : Ω.IsLipschitzDomain E) :
    frontier Ω ⊆ essentialBoundary μ Ω := by
  intro x hx
  refine mem_essentialBoundary.2 ⟨fun h1 ↦ ?_,
    fun h0 ↦ hΩ.not_hasDensityAt_zero_of_mem_frontier hx (mem_essentialExterior.1 h0)⟩
  -- The exterior `(closure Ω)ᶜ` is a Lipschitz domain with the same frontier, contained in `Ωᶜ`,
  -- and `Ωᶜ` has density zero where `Ω` has density one.
  rw [← essentialExterior_compl hΩ.isOpen.measurableSet.nullMeasurableSet] at h1
  refine hΩ.compl_closure.not_hasDensityAt_zero_of_mem_frontier (μ := μ) ?_
    (mem_essentialExterior.1 (essentialExterior_anti (compl_subset_compl.2 subset_closure) h1))
  rwa [frontier_compl, hΩ.frontier_closure]

/-- **The essential boundary of a Lipschitz domain is its frontier.** Against an additive Haar
measure, the points at which a Lipschitz domain has neither density zero nor density one are
exactly its frontier points. -/
theorem essentialBoundary_eq_frontier (hΩ : Ω.IsLipschitzDomain E) :
    essentialBoundary μ Ω = frontier Ω :=
  essentialBoundary_subset_frontier.antisymm hΩ.frontier_subset_essentialBoundary

/-- The indicator of a Lipschitz domain, an open set, is locally integrable. -/
private theorem locallyIntegrableOn_indicator (hΩ : Ω.IsLipschitzDomain E) (U : Set F) :
    LocallyIntegrableOn (Ω.indicator (1 : F → ℝ)) U μ :=
  ((locallyIntegrable_const 1).indicator hΩ.isOpen.measurableSet).locallyIntegrableOn U

end EssentialBoundary

section Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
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

/-- **Almost every frontier point of a Lipschitz domain is a reduced-boundary point.** In dimension
`n ≥ 2`, for every open `U` the part in `U` of the frontier of a Lipschitz domain `Ω` and the
reduced boundary of `Ω` in `U` agree up to an `Hⁿ⁻¹`-null set. -/
theorem frontier_inter_ae_eq_reducedBoundary (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E)
    (U : Opens F) :
    (frontier Ω ∩ U : Set F) =ᵐ[μHE[finrank ℝ F - 1]] reducedBoundary μ U Ω := by
  simpa only [hΩ.essentialBoundary_eq_frontier] using
    essentialBoundary_inter_ae_eq_reducedBoundary hn
      (hΩ.locallyIntegrableOn_indicator (μ := μ) U)
      fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK

/-- **The perimeter of a Lipschitz domain is the Hausdorff measure of its frontier.** In dimension
`n ≥ 2`, a Lipschitz domain `Ω` has `P(Ω; U) = Hⁿ⁻¹(frontier Ω ∩ U)` in every open set `U`. No
boundedness of `Ω` is needed. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_inter (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) :
    perimeter volume U Ω = μHE[finrank ℝ F - 1] (frontier Ω ∩ U) := by
  rw [perimeter_eq_euclideanHausdorffMeasure_reducedBoundary hn
      (hΩ.locallyIntegrableOn_indicator U)
      fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK,
    ← measure_congr (hΩ.frontier_inter_ae_eq_reducedBoundary hn U)]

/-- **The perimeter of a Lipschitz domain is the Hausdorff measure of its frontier.** In dimension
`n ≥ 2`, a Lipschitz domain `Ω` has `P(Ω) = Hⁿ⁻¹(frontier Ω)`: its surface area, defined as its
perimeter, is the Hausdorff area of its boundary. For unbounded `Ω` both sides may be infinite. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) : perimeter volume ⊤ Ω = μHE[finrank ℝ F - 1] (frontier Ω) := by
  simpa using hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier_inter hn ⊤

/-- **A bounded Lipschitz domain has finite perimeter**, with respect to every additive Haar
measure. -/
theorem perimeter_lt_top (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) :
    perimeter μ ⊤ Ω < ∞ := by
  refine (perimeter_le_mul_hausdorffMeasure_frontier_inter μ ⊤ Ω).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ?_)
  simpa using Measure.euclideanHausdorffMeasure_lt_top_iff.1
    (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb)

end Perimeter

end Set.IsLipschitzDomain
