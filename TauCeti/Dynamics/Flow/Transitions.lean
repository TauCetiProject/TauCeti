/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Transitive
public import TauCeti.Dynamics.Transitions
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bounded orbit transitions of flows

For a transitive flow on a compact uniform space and any entourage, a finite set of times
suffices to connect neighborhoods of arbitrary pairs of points. This is the flow form of
`AddAction.exists_finite_transitions`; the `_of_metric` form states it for balls of a positive
radius in a compact pseudometric space. For a flow of `ℝ` that is transitive in forward time,
any two points are joined up to a given distance by an orbit segment whose length lies between a
prescribed lower bound and an upper bound that does not depend on the points
(`Flow.exists_forall_exists_dist_lt_of_isTopologicallyTransitive_restrictNonneg`).
-/

public section

open Uniformity

namespace Flow

variable {τ X : Type*} [TopologicalSpace τ] [AddMonoid τ]

/-- A transitive flow on a compact uniform space has a finite set of times at which one can
connect the `U`-neighborhoods of any two points, for each entourage `U`. The acting monoid does
not need an order. -/
theorem IsTopologicallyTransitive.exists_finite_orbit_transitions [UniformSpace X]
    [CompactSpace X] {g : Flow τ X} (hg : g.IsTopologicallyTransitive) {U : SetRel X X}
    (hU : U ∈ 𝓤 X) :
    ∃ s : Finset τ, ∀ x z : X, ∃ t ∈ s, ∃ y, (y, x) ∈ U ∧ (g t y, z) ∈ U :=
  let := g.toAddAction
  have : AddAction.IsTopologicallyTransitive τ X := isTopologicallyTransitive_def.mp hg
  -- `t +ᵥ y` is `g t y` by definition of `Flow.toAddAction`.
  AddAction.exists_finite_transitions τ hU

/-- A transitive flow on a compact pseudometric space has a finite set of times at which one can
connect any two balls of a fixed positive radius. -/
theorem IsTopologicallyTransitive.exists_finite_orbit_transitions_of_metric [PseudoMetricSpace X]
    [CompactSpace X] {g : Flow τ X} (hg : g.IsTopologicallyTransitive) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset τ, ∀ x z : X, ∃ t ∈ s, ∃ y, dist y x < ε ∧ dist (g t y) z < ε :=
  hg.exists_finite_orbit_transitions (Metric.dist_mem_uniformity hε)

/-- For a flow on a compact space that is topologically transitive in forward time, any two points
are joined up to `α` by an orbit segment whose length lies between a given bound `R` and a bound
`M` that does not depend on the points. -/
theorem exists_forall_exists_dist_lt_of_isTopologicallyTransitive_restrictNonneg
    [PseudoMetricSpace X] [CompactSpace X] {g : Flow ℝ X}
    (h : g.restrictNonneg.IsTopologicallyTransitive) {α : ℝ} (hα : 0 < α) (R : ℝ) :
    ∃ M : ℝ, ∀ a b : X, ∃ (c : X) (m : ℝ), R ≤ m ∧ m ≤ M ∧ dist a c < α ∧ dist (g m c) b < α := by
  -- the time-`R` map is uniformly continuous, so it suffices to connect `a` to `g (-R) b`
  obtain ⟨ε, hε, hR⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (g.continuous_toFun R)) α hα
  obtain ⟨s, hs⟩ := h.exists_finite_orbit_transitions_of_metric (lt_min hε hα)
  refine ⟨R + ∑ t ∈ s, (t : ℝ), fun a b ↦ ?_⟩
  obtain ⟨t, ht, c, hca, hcb⟩ := hs a (g (-R) b)
  rw [lt_min_iff] at hca hcb
  rw [restrictNonneg, restrictAddSubmonoid_apply] at hcb
  have ht₀ (u : AddSubmonoid.nonneg ℝ) : 0 ≤ (u : ℝ) := AddSubmonoid.mem_nonneg.1 u.prop
  refine ⟨c, R + t, le_add_of_nonneg_right (ht₀ t),
    (add_le_add_iff_left R).2 (Finset.single_le_sum (fun i _ ↦ ht₀ i) ht),
    by rw [dist_comm]; exact hca.2, ?_⟩
  have := hR hcb.1
  rwa [map_apply_map_neg, ← g.map_add] at this

end Flow
