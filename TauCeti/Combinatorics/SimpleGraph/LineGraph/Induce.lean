/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Induced subgraphs and line graphs

Restricting the edge set corresponds to taking an induced subgraph of the line graph.
Restricting the vertex set while keeping all endpoints leaves the line graph unchanged up to
isomorphism. Together these operations realize every finite induced subgraph of a line graph
as the line graph of a finite graph.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The graph induced on a set of vertices of the line graph is the line graph of the
spanning subgraph with exactly those edges. -/
noncomputable def induceLineGraphIso (s : Set G.edgeSet) :
    G.lineGraph.induce s ≃g (fromEdgeSet (Subtype.val '' s)).lineGraph where
  toEquiv := (Equiv.Set.image Subtype.val s Subtype.val_injective).trans
    (Set.equivOfEq (edgeSet_fromEdgeSet_of_subset (Subtype.coe_image_subset _ s)).symm)
  map_rel_iff' := by
    intro e f
    simp only [induce_adj, lineGraph_adj_iff_exists, Equiv.trans_apply,
      Set.equivOfEq_apply, Equiv.Set.image_apply, ne_eq, Subtype.ext_iff]

/-- Restricting the edge set keeps the underlying unordered pair. -/
@[simp]
theorem coe_induceLineGraphIso_apply (s : Set G.edgeSet) (e : s) :
    (G.induceLineGraphIso s e : Sym2 V) = e.val.val := by
  simp [induceLineGraphIso]

variable {G} {s : Set V}

/-- Discarding isolated vertices does not change the line graph up to isomorphism. -/
noncomputable def lineGraphInduceIso (h : G.support ⊆ s) :
    (G.induce s).lineGraph ≃g G.lineGraph := by
  refine RelIso.ofSurjective (Copy.induce G s).toLineGraphEmbedding ?_
  have he := congrArg SimpleGraph.edgeSet (spanningCoe_induce_eq_self.mpr h)
  rw [spanningCoe, edgeSet_map, Set.image_eq_iff_surjOn_mapsTo] at he
  -- Both maps send each edge to its image under Sym2.map Subtype.val.
  have hcoe : ⇑(Copy.induce G s).toLineGraphEmbedding = he.2.restrict :=
    funext fun _ ↦ Subtype.ext rfl
  rw [hcoe]
  exact he.2.restrict_surjective_iff.mpr he.1

/-- The isomorphism forgetting isolated vertices sends edges along the vertex inclusion. -/
@[simp]
theorem coe_lineGraphInduceIso_apply (h : G.support ⊆ s) (e : (G.induce s).edgeSet) :
    (lineGraphInduceIso h e : Sym2 V) = e.val.map Subtype.val := by
  rfl

end SimpleGraph
