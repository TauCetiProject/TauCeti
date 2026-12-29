/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.MeasureTheory.Covering.EssentialBoundary.LevelSet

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

Pointwise, a point of the graph at which the function is differentiable is an essential boundary
point of the epigraph (`TauCeti.mem_essentialBoundary_of_eventually_mem_iff`), since near it the
set is the superlevel set of the height above the graph, a function with nonzero derivative
(`TauCeti.exists_hasFDerivAt_fst_sub_comp_snd`). Every frontier point of a local epigraph is such
a graph point (`TauCeti.fst_eq_of_mem_frontier_of_eventually_mem_iff`).

## Main results

* `Set.IsLipschitzDomain.frontier_subset_essentialBoundary`: the frontier of a Lipschitz domain
  lies in its essential boundary.
* `Set.IsLipschitzDomain.essentialBoundary_eq_frontier`: the essential boundary of a Lipschitz
  domain is its frontier.
* `TauCeti.exists_hasFDerivAt_fst_sub_comp_snd`: the height above a graph has nonzero derivative
  at a point where the graph is differentiable.
* `TauCeti.mem_essentialBoundary_of_eventually_mem_iff`: a point of a differentiable graph is an
  essential boundary point of the epigraph.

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

namespace TauCeti

open Filter Topology

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set F}
  {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {x : F}

/-- The height `z ↦ (e z).fst - γ (e z).snd` of `e z` above the graph of `γ` has the nonzero
derivative `z ↦ (A z).fst - D (A z).snd` at `x`, where `A` is the linear part of `e` and `D` the
derivative of `γ` at `(e x).snd`. -/
theorem exists_hasFDerivAt_fst_sub_comp_snd {D : E →L[ℝ] ℝ} (hγ : HasFDerivAt γ D (e x).snd) :
    ∃ ℓ : F →L[ℝ] ℝ, ℓ ≠ 0 ∧
      (∀ z, ℓ z = (e.linearIsometryEquiv z).fst - D (e.linearIsometryEquiv z).snd) ∧
      HasFDerivAt (fun z => (e z).fst - γ (e z).snd) ℓ x := by
  set A := e.linearIsometryEquiv
  set ℓ : F →L[ℝ] ℝ := (WithLp.fstL 2 ℝ ℝ E - D.comp (WithLp.sndL 2 ℝ ℝ E)).comp
    (A.toContinuousLinearEquiv : F →L[ℝ] WithLp 2 (ℝ × E))
  have hℓ (z : F) : ℓ z = (A z).fst - D (A z).snd := by simp [ℓ]
  refine ⟨ℓ, fun h => ?_, hℓ, ((WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp x e.hasFDerivAt).sub
    (hγ.comp x ((WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp x e.hasFDerivAt))⟩
  simpa [hℓ] using congrArg (fun f : F →L[ℝ] ℝ => f (A.symm (WithLp.toLp 2 (1, 0)))) h

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F}
  [μ.IsAddHaarMeasure]

/-- **A point of a differentiable graph is an essential boundary point of the epigraph.** Let
`e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` be an affine isometry and let `x` be a point with
`e x = (γ y, y)`, near which a set `s` is the strict epigraph `{z | γ (e z).snd < (e z).fst}`. If
`γ` is differentiable at `y`, then, against an additive Haar measure, `s` has neither density zero
nor density one at `x`. -/
theorem mem_essentialBoundary_of_eventually_mem_iff {D : E →L[ℝ] ℝ}
    (hγ : HasFDerivAt γ D (e x).snd) (hx : (e x).fst = γ (e x).snd)
    (hs : ∀ᶠ z in 𝓝 x, z ∈ s ↔ γ (e z).snd < (e z).fst) : x ∈ essentialBoundary μ s := by
  obtain ⟨ℓ, hℓ0, -, hu⟩ := exists_hasFDerivAt_fst_sub_comp_snd hγ
  -- Near `x`, the set `s` is the superlevel set of the height through `x`, which is `0`.
  rw [mem_essentialBoundary_congr_of_eventuallyEq
    (t := {z | (e x).fst - γ (e x).snd < (e z).fst - γ (e z).snd}) ?_]
  · exact hu.mem_essentialBoundary_setOf_lt hℓ0
  filter_upwards [hs] with z hz
  rw [hz, hx, sub_self, sub_pos]

end Graph

end TauCeti
