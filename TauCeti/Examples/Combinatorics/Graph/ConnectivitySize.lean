/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

/-!
# Small examples of multigraph connectivity

This file computes the component count, vertex connectivity and edge connectivity of the three
smallest multigraphs relevant to the size conventions: the empty graph, one isolated vertex, and
two vertices joined by one edge. The first two have vertex connectivity zero and edge connectivity
infinity. The single edge has both connectivities equal to one.

These examples distinguish the two numerical conventions on a subsingleton actual vertex set and
check that the size condition in vertex connectivity gives the expected value on a single edge.
-/

open Set
open scoped Graph

/-! ### The empty graph -/

example :
    (Graph.noEdge Set.univ Unit : Graph Empty Unit).componentCount = 0 := by
  rw [Set.univ_eq_empty_iff.mpr inferInstance, Graph.noEdge_empty]
  exact Graph.componentCount_bot

example :
    (Graph.noEdge Set.univ Unit : Graph Empty Unit).vertexConnectivity = 0 :=
  Graph.vertexConnectivity_of_subsingleton

example :
    (Graph.noEdge Set.univ Unit : Graph Empty Unit).edgeConnectivity = ⊤ :=
  Graph.edgeConnectivity_eq_top_of_subsingleton Set.subsingleton_of_subsingleton

/-! ### One isolated vertex -/

example :
    (Graph.noEdge Set.univ Unit : Graph Unit Unit).componentCount = 1 := by
  rw [Set.univ_unique]
  exact Graph.componentCount_noEdge_singleton ()

example :
    (Graph.noEdge Set.univ Unit : Graph Unit Unit).vertexConnectivity = 0 :=
  Graph.vertexConnectivity_of_subsingleton

example :
    (Graph.noEdge Set.univ Unit : Graph Unit Unit).edgeConnectivity = ⊤ :=
  Graph.edgeConnectivity_eq_top_of_subsingleton Set.subsingleton_of_subsingleton

/-! ### One edge -/

example :
    (Graph.banana false true Set.univ : Graph Bool Unit).componentCount = 1 :=
  Graph.componentCount_banana Set.univ_nonempty

example :
    (Graph.banana false true Set.univ : Graph Bool Unit).edgeConnectivity = 1 := by
  simpa using (Graph.edgeConnectivity_banana (F := (Set.univ : Set Unit)) Bool.false_ne_true)

example :
    (Graph.banana false true Set.univ : Graph Bool Unit).vertexConnectivity = 1 :=
  Graph.vertexConnectivity_banana Bool.false_ne_true Set.univ_nonempty
