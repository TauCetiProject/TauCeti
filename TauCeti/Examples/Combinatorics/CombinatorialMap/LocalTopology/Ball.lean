/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Ball
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SimpleBoundary

/-!
# Examples of balls of rooted maps

The single edge and the loop are their own balls of every radius `r ≥ 1`. The ball of radius `0` of
the single edge is the vertex map, although the root vertex is at distance `0` from itself: the ball
keeps the edges with an endpoint at distance strictly less than the radius.

The ball of radius `1` of the triangle on the sphere consists of the two edges at the root vertex:
the edge between the two neighbours of the root vertex, both at distance `1`, is dropped. The ball
is the path of two edges rooted at its middle vertex, whose only face has degree `4`.
-/

open Equiv

public section

namespace TauCeti.Examples.Ball

open TauCeti.CombinatorialMap TauCeti.Examples.BipartiteMap TauCeti.Examples.ContourMap
  TauCeti.Examples.SimpleBoundaryMap TauCeti.Examples.SmallMaps

/-! ### Maps with one edge -/

/-- The single edge, rooted at the dart `0`. -/
def rootedSingleEdge : RootedClassOf 0 :=
  RootedClass.mk (rootDart 0) ⟨singleEdge, isPlanar_singleEdge.isConnected⟩

/-- `rootedSingleEdge` is the rooted class of the map `singleEdge` at the dart `0`. -/
theorem rootedSingleEdge_def : rootedSingleEdge =
    RootedClass.mk (rootDart 0) ⟨singleEdge, isPlanar_singleEdge.isConnected⟩ := (rfl)

/-- The loop, rooted at the dart `0`. -/
def rootedLoop : RootedClassOf 0 :=
  RootedClass.mk (rootDart 0) ⟨loop, isPlanar_loop.isConnected⟩

/-- `rootedLoop` is the rooted class of the map `loop` at the dart `0`. -/
theorem rootedLoop_def : rootedLoop =
    RootedClass.mk (rootDart 0) ⟨loop, isPlanar_loop.isConnected⟩ := (rfl)

example {r : ℕ} (hr : 0 < r) :
    RootedMap.ball r (.ofClass rootedSingleEdge) = .ofClass rootedSingleEdge :=
  RootedMap.ball_ofClass_eq_self_of_pos _ hr

example {r : ℕ} (hr : 0 < r) : RootedMap.ball r (.ofClass rootedLoop) = .ofClass rootedLoop :=
  RootedMap.ball_ofClass_eq_self_of_pos _ hr

example : RootedMap.ball 0 (.ofClass rootedSingleEdge) = .vertexMap := RootedMap.ball_zero _

/-! ### The triangle -/

/-- The ball of radius `1` of the triangle keeps all the darts except those of the edge `{2, 3}`
between the two neighbours of the root vertex. -/
theorem ballDarts_triangle : triangle.ballDarts 0 1 = {2, 3}ᶜ := by
  ext d
  simp only [mem_ballDarts, Nat.cast_one, Order.lt_one_iff, SimpleGraph.edist_eq_zero_iff,
    vertexOf_eq_vertexOf_iff, triangle_σ, triangle_α, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert d
  decide

/-- The path of two edges is the submap of the triangle on the edges at the root vertex. -/
theorem isSubmapOn_cherry :
    triangle.IsSubmapOn (triangle.ballDarts 0 1) cherry ![0, 1, 5, 4] := by
  rw [ballDarts_triangle, isSubmapOn_iff, triangle_σ, triangle_α, cherry_σ, cherry_α]
  set σ : Perm (Fin 6) := swap 0 5 * swap 1 2 * swap 3 4
  have h0 : inducedMap σ {2, 3}ᶜ 0 = 5 := (inducedMap_of_apply_mem (by decide)).trans (by decide)
  have h5 : inducedMap σ {2, 3}ᶜ 5 = 0 := (inducedMap_of_apply_mem (by decide)).trans (by decide)
  -- The rotation sends `1` to `2` and `4` to `3`, which are dropped, and then comes back.
  have h1 : inducedMap σ {2, 3}ᶜ 1 = 1 :=
    (σ.injective.inducedMap_compl_pair_of_apply_eq (by decide) (by decide)).trans (by decide)
  have h4 : inducedMap σ {2, 3}ᶜ 4 = 4 := by
    rw [Set.pair_comm]
    exact (σ.injective.inducedMap_compl_pair_of_apply_eq (by decide) (by decide)).trans (by decide)
  refine ⟨by decide, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · ext d
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert d
    decide
  · revert x
    decide
  · fin_cases x <;> simp [h0, h1, h4, h5, swap_apply_def]

-- The ball of radius `1` of the triangle is the path of two edges, rooted at its middle vertex.
example : RootedMap.ball 1
      (.ofClass (n := 2) (RootedClass.mk (rootDart 2)
        ⟨triangle, isPlanar_triangle.isConnected⟩)) =
    .ofClass (n := 1) (RootedClass.mk (rootDart 1) ⟨cherry, isPlanar_cherry.isConnected⟩) := by
  rw [RootedMap.ball_ofClass_mk_eq_iff, isBall_iff, isRootedSubmap_ofClass_mk]
  exact ⟨_, isSubmapOn_cherry, rfl⟩

-- The only face of this ball has degree `4`, while the two faces of the triangle have degree `3`.
example (d : Fin 4) : cherry.faceDegree d = 4 := isQuadrangulation_iff.1 isQuadrangulation_cherry d

end TauCeti.Examples.Ball
