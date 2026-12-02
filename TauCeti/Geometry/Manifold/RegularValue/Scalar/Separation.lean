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
    exact Filter.range_mem_map
  obtain ⟨_, hlu, u, rfl⟩ := Filter.Eventually.exists_lt hr
  obtain ⟨_, hlv, v, rfl⟩ := Filter.Eventually.exists_gt hr
  intro hc
  obtain ⟨y, hy, hay⟩ := hc.intermediate_value
    (show u ∈ ({z | f z = a}ᶜ : Set M) from hlu.ne)
    (show v ∈ ({z | f z = a}ᶜ : Set M) from hlv.ne')
    hf.continuousOn ⟨hlu.le, hlv.le⟩
  exact hy hay

end TauCeti
