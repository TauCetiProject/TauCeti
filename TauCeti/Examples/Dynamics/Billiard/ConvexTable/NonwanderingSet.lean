/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.NonwanderingSet

/-!
# The billiard ball map of a convex table has no wandering points: checks

Checks for `TauCeti.ConvexTable.nonwanderingSet_closedBilliardHomeomorph`: every point of the
closed cylinder `AddCircle ℓ × [0, π]` is non-wandering for the extended billiard map `T'`:

* on the circle of radius `R`, a table of class `C^∞`, every point of the closed cylinder is
  non-wandering;
* the theorem needs no second derivative: on a table of class `C¹`, a state of the open
  cylinder is non-wandering;
* for every table, the points of the boundary circle `δ = 0` are non-wandering because they are
  fixed by `T'`, independently of the measure argument for the interior.
-/

public section

open Set Function TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableNonwanderingSet

/-- On the circle every point of the closed cylinder is non-wandering. -/
example (R : ℝ) [Fact (0 < 2 * Real.pi * R)] :
    nonwanderingSet (circle R).closedBilliardHomeomorph = univ :=
  (circle R).nonwanderingSet_closedBilliardHomeomorph

/-- A table of class `C¹` only, whose billiard map need not be differentiable, has no wandering
points either: the state `(θ, π/2)` leaving `γ(θ)` along the inner normal is non-wandering. -/
example {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable 1 ℓ) (θ : AddCircle ℓ) :
    (θ, (⟨Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : Icc 0 Real.pi)) ∈
      nonwanderingSet T.closedBilliardHomeomorph :=
  T.nonwanderingSet_closedBilliardHomeomorph ▸ mem_univ _

/-- The points of the boundary circle `δ = 0` are fixed by the extended billiard map, hence
non-wandering, for every table. -/
example {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) (θ : AddCircle ℓ) :
    (θ, (⟨0, le_rfl, Real.pi_pos.le⟩ : Icc 0 Real.pi)) ∈
      nonwanderingSet T.closedBilliardHomeomorph :=
  IsFixedPt.mem_nonwanderingSet (T.closedBilliardHomeomorph_zero θ)

end TauCeti.Examples.ConvexTableNonwanderingSet
