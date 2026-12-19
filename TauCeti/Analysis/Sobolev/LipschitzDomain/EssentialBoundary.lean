/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity

/-!
# The essential boundary of a Lipschitz domain

Against every additive Haar measure, the essential boundary of a Lipschitz domain `Ω`, the set of
points at which `Ω` has neither density zero nor density one, is its topological frontier
(`Set.IsLipschitzDomain.essentialBoundary_eq_frontier`).

At a frontier point a chart places, in every small ball, a ball of a fixed proportion of the radius
inside `Ω` (`Set.IsLipschitzChart.exists_ball_subset_inter_ball`), so `Ω` does not have density
zero there. The same holds for the exterior `(closure Ω)ᶜ`, again a Lipschitz domain with the same
frontier and contained in `Ωᶜ`, so `Ω` does not have density one there either. No compactness of
the frontier is needed, unlike the uniform density bounds of
`TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity`.

## Main results

* `Set.IsLipschitzDomain.frontier_subset_essentialBoundary`: the frontier of a Lipschitz domain
  lies in its essential boundary.
* `Set.IsLipschitzDomain.essentialBoundary_eq_frontier`: the essential boundary of a Lipschitz
  domain is its frontier.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 16.2.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §5.8 and §5.11.
-/

public section

open MeasureTheory Metric Set TauCeti

namespace Set.IsLipschitzDomain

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


end Set.IsLipschitzDomain
