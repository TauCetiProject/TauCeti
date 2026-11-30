/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Transitive
public import TauCeti.Dynamics.Transitions

/-!
# Bounded orbit transitions of flows

For a transitive flow on a compact uniform space and any entourage, a finite set of times
suffices to connect neighborhoods of arbitrary pairs of points. This is the flow form of
`AddAction.exists_finite_transitions`; the `_of_metric` form states it for balls of a positive
radius in a compact pseudometric space.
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

end Flow
