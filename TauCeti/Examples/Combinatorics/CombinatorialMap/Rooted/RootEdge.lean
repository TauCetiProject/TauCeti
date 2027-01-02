/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.RootEdge
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import TauCeti.Examples.Combinatorics.CombinatorialMap.Bipartite
import TauCeti.Examples.Combinatorics.CombinatorialMap.InsertEdge

/-!
# Examples of root edges

The single edge is the join of two vertex maps and has a root face of degree `2`. The loop is the
insertion of a root edge into the vertex map and has a root face of degree `1`. By
`TauCeti.RootedMap.edgeCount_eq_one_iff`, these are the only rooted maps with one edge.

The path with two edges, rooted at an end edge towards the middle, is the join of the vertex map and
the single edge. With the opposite root, the two parts are exchanged, and this is a different rooted
map. The root face has degree `4` in both cases.

Inserting a root edge into the single edge after one step gives the digon, with two parallel edges.
The root face has degree `2`, as before the insertion. -/

open Equiv

public section

namespace TauCeti.Examples.CombinatorialMap

open TauCeti.CombinatorialMap TauCeti.RootedMap TauCeti.Examples.SmallMaps
  TauCeti.Examples.BipartiteMap

/-- The single edge is the join of two vertex maps. -/
theorem ofMap_singleEdge :
    ofMap singleEdge (some 0) (isConnectedAt_some_iff.2 isPlanar_singleEdge.isConnected) =
      joinRootEdge vertexMap vertexMap := by
  have h := singleEdge.two_mul_edgeCount
  refine (edgeCount_eq_one_iff.1 (by simpa using h)).resolve_right fun h ↦ ?_
  simpa [faceDegree_singleEdge] using congrArg rootFaceDegree h

/-- The loop is the insertion of a root edge into the vertex map. -/
theorem ofMap_loop : ofMap loop (some 0) (isConnectedAt_some_iff.2 isPlanar_loop.isConnected) =
    insertRootEdge vertexMap 0 := by
  have h := loop.two_mul_edgeCount
  refine (edgeCount_eq_one_iff.1 (by simpa using h)).resolve_left fun h ↦ ?_
  simpa [faceDegree_loop] using congrArg rootFaceDegree h

/-- The root face of the single edge has degree `2`, and that of the loop has degree `1`. -/
example : (joinRootEdge vertexMap vertexMap).rootFaceDegree = 2 ∧
    (insertRootEdge vertexMap 0).rootFaceDegree = 1 := by
  simp

/-- The path with two edges has a root face of degree `4`. -/
example : (joinRootEdge vertexMap (joinRootEdge vertexMap vertexMap)).edgeCount = 2 ∧
    (joinRootEdge vertexMap (joinRootEdge vertexMap vertexMap)).rootFaceDegree = 4 := by
  simp

/-- The two parts of the path with two edges are ordered. -/
example : joinRootEdge vertexMap (joinRootEdge vertexMap vertexMap) ≠
    joinRootEdge (joinRootEdge vertexMap vertexMap) vertexMap := by
  simp [eq_comm (a := vertexMap)]

/-- Inserting a root edge into the single edge after one step gives the digon. -/
example : insertRootEdge (joinRootEdge vertexMap vertexMap) 1 =
    ofMap digon (some 2) (isConnectedAt_some_iff.2 isPlanar_digon.isConnected) := by
  rw [← ofMap_singleEdge, insertRootEdge_ofMap, ofMap_eq_ofMap_iff]
  simpa using exists_transport_insertChord_singleEdge_eq_digon

/-- This map with two edges has a root face of degree `2`, like the single edge. -/
example : (insertRootEdge (joinRootEdge vertexMap vertexMap) 1).edgeCount = 2 ∧
    (insertRootEdge (joinRootEdge vertexMap vertexMap) 1).rootFaceDegree = 2 := by
  simp

end TauCeti.Examples.CombinatorialMap
