/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Factorization
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separation by a regular scalar level

A nonempty regular level of a continuous real-valued function on a boundaryless manifold
disconnects its complement. The scalar function takes values strictly above and below
the level near every regular point, and the intermediate value property excludes a
connected complement.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x : M} {a : ℝ}

/-- The complement of a level containing a regular point is disconnected. -/
theorem IsRegularPoint.not_isPreconnected_compl_level
    (hreg : IsRegularPoint I 𝓘(ℝ) f x) (hf : Continuous f)
    (hfx : ContMDiffAt I 𝓘(ℝ) 1 f x) (hx : f x = a) :
    ¬ IsPreconnected ({y | f y = a}ᶜ : Set M) := by
  have hr : range f ∈ 𝓝 a := by
    rw [← hx, ← hreg.map_nhds_eq hfx one_ne_zero]
    exact Filter.mem_map.2 (Filter.Eventually.of_forall fun y ↦ mem_range_self y)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hr
  have hm : a - ε / 2 ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hp : a + ε / 2 ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨u, hu⟩ := hball hm
  obtain ⟨v, hv⟩ := hball hp
  have hlu : f u < a := by rw [hu]; linarith
  have hlv : a < f v := by rw [hv]; linarith
  intro hc
  obtain ⟨y, hy, hay⟩ := hc.intermediate_value
    (show u ∈ ({z | f z = a}ᶜ : Set M) from hlu.ne)
    (show v ∈ ({z | f z = a}ᶜ : Set M) from hlv.ne')
    hf.continuousOn ⟨hlu.le, hlv.le⟩
  exact hy hay

end TauCeti
