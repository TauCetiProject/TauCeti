/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Preferred chart readings of differentiable sections

A preferred chart reading is locally linear in the section and detects its zeros. The reading
of an analytic section is analytic at the chart centre. On a curve, the isolated-zero theorem
then gives a local dichotomy for the section itself, without any change of charts.
-/

public section

open Bundle Filter TauCeti
open scoped Manifold ContDiff Topology

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : X → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

section

variable [ChartedSpace E X] {n : ℕ∞ω}

/-- The preferred chart reading of an analytic section is analytic at the chart centre. -/
theorem analyticAt_preferredChartReading (s : Cₛ^ω⟮𝓘(𝕜, E); F, V⟯) (x : X) :
    AnalyticAt 𝕜 (preferredChartReading E F s x) (chartAt E x x) :=
  ((Bundle.contMDiffAt_section_iff x).mp (s.contMDiff x)).contDiffAt_comp_extChartAt_symm.analyticAt

section

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

variable (𝕜 E F V n) in
private theorem eventually_reading_linearEquiv (x : X) :
    ∀ᶠ y in 𝓝 x, ∃ e : V y ≃ₗ[𝕜] F, ∀ s : Cₛ^n⟮𝓘(𝕜, E); F, V⟯,
      preferredChartReading E F s x (chartAt E x y) = e (s y) := by
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    (trivializationAt F V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)]
    with y hy he
  exact ⟨(trivializationAt F V x).linearEquivAt 𝕜 y he,
    fun s ↦ preferredChartReading_chartAt E F s hy⟩

/-- Near the chart centre, the preferred chart reading detects zeros of the section. -/
theorem eventually_preferredChartReading_eq_zero_iff (s : Cₛ^n⟮𝓘(𝕜, E); F, V⟯) (x : X) :
    ∀ᶠ y in 𝓝 x, preferredChartReading E F s x (chartAt E x y) = 0 ↔ s y = 0 := by
  filter_upwards [eventually_reading_linearEquiv 𝕜 E F V n x] with y hy
  obtain ⟨e, he⟩ := hy
  rw [he, map_eq_zero_iff e e.injective]

end

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

variable (𝕜 E F V n) in
/-- Near the chart centre, evaluation of the preferred chart reading is linear in the section. -/
theorem eventually_isLinearMap_preferredChartReading (x : X) :
    ∀ᶠ z in 𝓝 (chartAt E x x),
      IsLinearMap 𝕜 (fun s : Cₛ^n⟮𝓘(𝕜, E); F, V⟯ ↦ preferredChartReading E F s x z) := by
  rw [(chartAt E x).eventually_nhds _ (mem_chart_source E x)]
  filter_upwards [eventually_reading_linearEquiv 𝕜 E F V n x] with y hy
  obtain ⟨e, he⟩ := hy
  simp only [he]
  exact ⟨fun s t ↦ e.map_add (s y) (t y), fun c s ↦ e.map_smul c (s y)⟩

end

variable [ChartedSpace 𝕜 X] [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V]

/-- At any point of a curve, an analytic section vanishes on a neighbourhood or is nonzero
on a punctured neighbourhood. -/
theorem eventually_eq_zero_or_eventually_ne_zero (s : Cₛ^ω⟮𝓘(𝕜); F, V⟯) (x : X) :
    (∀ᶠ y in 𝓝 x, s y = 0) ∨ ∀ᶠ y in 𝓝[≠] x, s y ≠ 0 := by
  have hr := s.eventually_preferredChartReading_eq_zero_iff x
  have hc := mem_chart_source 𝕜 x
  rcases (s.analyticAt_preferredChartReading x).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact Or.inl ((eventually_congr hr).mp (((chartAt 𝕜 x).eventually_nhds _ hc).mp h))
  · right
    filter_upwards [((chartAt 𝕜 x).tendsto_nhdsNE hc).eventually h,
      eventually_nhdsWithin_of_eventually_nhds hr] with y hy he
    exact fun h₀ ↦ hy (he.mpr h₀)

end ContMDiffSection
