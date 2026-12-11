/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Isomorphisms of line graphs

The isomorphism `SimpleGraph.Iso.lineGraph` sends each edge to its image under the original
graph isomorphism. `SimpleGraph.Iso.coe_lineGraph_apply` expresses this on unordered pairs.
-/

public section

namespace SimpleGraph

variable {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}

/-- The line graph isomorphism sends an edge to its image as an unordered pair of vertices. -/
@[simp]
theorem Iso.coe_lineGraph_apply (e : H ≃g H') (f : H.edgeSet) :
    (e.lineGraph f : Sym2 W') = (f : Sym2 W).map e := by
  simp [Iso.lineGraph, Copy.lineGraph, Copy.toLineGraphEmbedding]

end SimpleGraph
