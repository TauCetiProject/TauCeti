/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import TauCeti.Combinatorics.SimpleGraph.Coloring.Brooks.Equality
import TauCeti.Combinatorics.SimpleGraph.Enumeration
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Brooks' theorem on six labelled vertices

Of the 32,768 simple graphs on six labelled vertices, exactly 26,703 are connected
and noncomplete. Since an odd cycle has odd order, Brooks' theorem gives each of these
graphs a colouring with as many colours as its maximum degree.

## References

* R. L. Brooks, *On colouring the nodes of a network*, 1941.
-/

namespace TauCeti.ColoringExample

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- There are 32,768 simple graphs on six labelled vertices. -/
public theorem card_simpleGraph_of_card_eq_six (hV : Fintype.card V = 6) :
    Nat.card (SimpleGraph V) = 32768 := by
  rw [card_simpleGraph, Nat.card_eq_fintype_card, hV]
  decide

/-- Exactly 26,703 graphs on six labelled vertices are connected and noncomplete. -/
public theorem card_connected_ne_top_of_card_eq_six (hV : Fintype.card V = 6) :
    Nat.card {G : SimpleGraph V // G.Connected ∧ G ≠ ⊤} = 26703 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have he : {G : SimpleGraph V | G.Connected ∧ G ≠ ⊤} =
      {G : SimpleGraph V | G.Connected} \ {⊤} := by
    ext
    simp
  rw [← Set.ncard_ofPred, he,
    Set.ncard_sdiff_singleton_of_mem (a := ⊤) (by simp),
    Set.ncard_ofPred, card_connected, Nat.card_eq_fintype_card, hV, connectedGraphCount_six]

/-- A preconnected noncomplete graph on six vertices is colourable with `Δ` colours,
where `Δ` is its maximum degree. -/
public theorem colorable_maxDegree_of_card_eq_six {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 6) (hc : G.Preconnected) (ht : G ≠ ⊤) : G.Colorable G.maxDegree :=
  hc.colorable_maxDegree_of_even_card ht (by rw [hV]; decide)

end TauCeti.ColoringExample
