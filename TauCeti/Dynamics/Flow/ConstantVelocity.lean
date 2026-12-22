/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# The flow of a constant vector field

On a real topological module `G`, the flow of the constant vector field `v : G` translates each
point along `v`: at time `t` it sends `x` to `x + t • v` (`TauCeti.constantVelocityFlow`).

## Main definitions

* `TauCeti.constantVelocityFlow v`: the flow `(t, x) ↦ x + t • v` of a constant vector field.
-/

public section

namespace TauCeti

variable {G : Type*} [TopologicalSpace G] [AddCommMonoid G] [ContinuousAdd G] [Module ℝ G]
  [ContinuousSMul ℝ G]

/-- The flow of the constant vector field `v` on a real topological module: at time `t` it sends
`x` to `x + t • v`. -/
def constantVelocityFlow (v : G) : Flow ℝ G where
  toFun t x := x + t • v
  cont' := continuous_snd.add (continuous_fst.smul continuous_const)
  map_add' t₁ t₂ x := by
    rw [add_smul, add_comm (t₁ • v), add_assoc]
  map_zero' x := by
    rw [zero_smul, add_zero]

@[simp]
theorem constantVelocityFlow_apply (v : G) (t : ℝ) (x : G) :
    constantVelocityFlow v t x = x + t • v :=
  (rfl)

end TauCeti
