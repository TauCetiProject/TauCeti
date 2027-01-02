/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SimpleCycle
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Examples of simple cycles

* The loop is a simple cycle with one dart. Its two faces are not joined by a path of the dual map
  that does not cross the loop.
* The torus map with one vertex and one face has a loop with this face on both sides. So planarity
  is needed for a simple cycle to have two different sides.
-/

public section

namespace TauCeti.Examples.SimpleCycle

open TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-- The loop is a simple cycle. -/
theorem isSimpleCycle_loop : loop.IsSimpleCycle ![0] :=
  isSimpleCycle_singleton_iff.2 <| by
    rw [vertexOf_eq_vertexOf_iff, loop_σ, loop_α]
    decide

-- The loop separates its two faces.
example : ¬ loop.DualReachableAvoiding (Set.range (loop.edgeOf ∘ ![0]))
    (loop.faceOf 0) (loop.faceOf (loop.α 0)) :=
  isSimpleCycle_loop.not_dualReachableAvoiding_faceOf_α isPlanar_loop 0 0

-- The dart `0` of the torus map is a simple cycle, and the same face is on both of its sides.
example : torus.IsSimpleCycle ![0] ∧ torus.DualReachableAvoiding (Set.range (torus.edgeOf ∘ ![0]))
    (torus.faceOf 0) (torus.faceOf (torus.α 0)) := by
  refine ⟨isSimpleCycle_singleton_iff.2 ?_, ?_⟩
  · rw [vertexOf_eq_vertexOf_iff, torus_σ, torus_α]
    decide
  · have h : torus.faceOf 0 = torus.faceOf (torus.α 0) := by
      rw [faceOf_eq_faceOf_iff, facePerm_def, torus_σ, torus_α]
      decide
    rw [h]

end TauCeti.Examples.SimpleCycle
