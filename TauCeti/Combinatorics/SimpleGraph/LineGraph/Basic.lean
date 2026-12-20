/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Isomorphisms and degrees of line graphs

The isomorphism `SimpleGraph.Iso.lineGraph` sends each edge to its image under the original
graph isomorphism. `SimpleGraph.Iso.coe_lineGraph_apply` expresses this on unordered pairs.

In the line graph, the edge `xy` is adjacent to the other edges at `x` and to the other edges at
`y`, and no edge other than `xy` itself is at both; so its degree is `d(x) + d(y) - 2`
(`SimpleGraph.degree_lineGraph`).
-/

public section

namespace SimpleGraph

variable {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}

/-- The line graph isomorphism sends an edge to its image as an unordered pair of vertices. -/
@[simp]
theorem Iso.coe_lineGraph_apply (e : H ≃g H') (f : H.edgeSet) :
    (e.lineGraph f : Sym2 W') = (f : Sym2 W).map e := by
  simp [Iso.lineGraph, Copy.lineGraph, Copy.toLineGraphEmbedding]

/-- The neighbours of the edge `xy` in the line graph, as unordered pairs, are the edges at `x`
or at `y` other than `xy` itself. -/
theorem image_val_neighborSet_lineGraph {x y : W} (h : H.Adj x y) :
    Subtype.val '' H.lineGraph.neighborSet ⟨s(x, y), h⟩ =
      (H.incidenceSet x ∪ H.incidenceSet y) \ {s(x, y)} := by
  ext f
  constructor
  · rintro ⟨⟨f, hf⟩, hadj, rfl⟩
    obtain ⟨hne, v, hv, hfv⟩ := lineGraph_adj_iff_exists.1 hadj
    refine ⟨?_, fun hf' ↦ hne (Subtype.ext (Set.mem_singleton_iff.1 hf').symm)⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [Or.inl ⟨hf, hfv⟩, Or.inr ⟨hf, hfv⟩]
  · rintro ⟨hf, hne⟩
    have hf' : f ∈ H.edgeSet := hf.elim (·.1) (·.1)
    refine ⟨⟨f, hf'⟩, lineGraph_adj_iff_exists.2
      ⟨fun h' ↦ hne (Set.mem_singleton_iff.2 (congrArg Subtype.val h').symm), ?_⟩, rfl⟩
    rcases hf with hf | hf
    exacts [⟨x, Sym2.mem_mk_left x y, hf.2⟩, ⟨y, Sym2.mem_mk_right x y, hf.2⟩]

/-- **The degree of an edge in the line graph.** The edge `xy` is adjacent in the line graph to
the `d(x) - 1` other edges at `x` and the `d(y) - 1` other edges at `y`. -/
theorem degree_lineGraph {x y : W} (h : H.Adj x y) [Fintype (H.neighborSet x)]
    [Fintype (H.neighborSet y)] [Fintype (H.lineGraph.neighborSet ⟨s(x, y), h⟩)] :
    H.lineGraph.degree ⟨s(x, y), h⟩ = H.degree x + H.degree y - 2 := by
  classical
  have hunion := Set.ncard_union_add_ncard_inter (H.incidenceSet x) (H.incidenceSet y)
  have hdiff := Set.ncard_sdiff_singleton_add_one (s := H.incidenceSet x ∪ H.incidenceSet y)
    (Or.inl (H.mk'_mem_incidenceSet_left_iff.2 h))
  rw [H.incidenceSet_inter_incidenceSet_of_adj h, Set.ncard_singleton, ncard_incidenceSet,
    ncard_incidenceSet] at hunion
  rw [← ncard_neighborSet, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_val_neighborSet_lineGraph h]
  omega

end SimpleGraph
