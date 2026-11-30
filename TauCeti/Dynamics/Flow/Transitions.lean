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

For a transitive flow on a compact pseudometric space and any positive tolerance, a finite set
of times suffices to connect neighborhoods of arbitrary pairs of points. This is the flow form of
`AddAction.exists_finite_transitions`.
-/

public section

namespace Flow

variable {τ X : Type*} [TopologicalSpace τ] [AddMonoid τ] [PseudoMetricSpace X] [CompactSpace X]

/-- A transitive flow on a compact space has a finite set of times at which one can connect
any two balls of a fixed positive radius. The acting monoid does not need an order. -/
theorem IsTopologicallyTransitive.exists_finite_orbit_transitions {g : Flow τ X}
    (hg : g.IsTopologicallyTransitive) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset τ, ∀ x z : X, ∃ t ∈ s, ∃ y,
      dist y x < ε ∧ dist (g t y) z < ε :=
  let := g.toAddAction
  have : AddAction.IsTopologicallyTransitive τ X := isTopologicallyTransitive_def.mp hg
  -- `t +ᵥ y` is `g t y` by definition of `Flow.toAddAction`.
  AddAction.exists_finite_transitions τ hε

end Flow
