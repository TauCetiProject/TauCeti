/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
import TauCeti.GroupTheory.LambdaTree.SerreGraph

/-!
# The four-point inequality for graph trees

The graph distance on a tree satisfies the four-point inequality. This gives access to the
metric theory of zero-hyperbolic spaces without having to insert points along the edges.

We use the integer-valued tree metric of `TauCeti.SerreGraph.IsTree.isTree_pathMetric` and
the four-point inequality `TauCeti.LambdaMetric.IsTree.four_point` for such metrics.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Among the three sums of opposite distances between four vertices of a tree, the largest
is attained at least twice. -/
theorem IsTree.dist_add_dist_le_max (hG : G.IsTree) (x y z w : V) :
    G.dist x y + G.dist z w ≤ max (G.dist x z + G.dist y w) (G.dist x w + G.dist y z) := by
  have ht := G.isTree_toSerreGraph_iff.2 hG
  have hc := G.preconnected_toSerreGraph_iff.2 hG.connected.preconnected
  have h := (ht.isTree_pathMetric (h := hc)).four_point x y z w
  simp only [TauCeti.SerreGraph.Preconnected.pathMetric_apply, toSerreGraph_dist] at h
  exact_mod_cast h

end SimpleGraph
