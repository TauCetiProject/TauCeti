/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Subgraphs of simple graphs

This file collects general lemmas for `SimpleGraph.Subgraph` extending Mathlib's subgraph API.

## Main results

* `SimpleGraph.Subgraph.encard_edgeSet_map`: mapping a subgraph along an injective graph
  homomorphism preserves its edge-set extended cardinality `Set.encard` in `ℕ∞`, and
  `SimpleGraph.Subgraph.ncard_edgeSet_map` its `Set.ncard`.
* `SimpleGraph.subgraphSumEquiv`: subgraphs of a disjoint sum `G ⊕g H` are pairs of subgraphs of
  `G` and `H`, and `SimpleGraph.ncard_edgeSet_subgraphSumEquiv_symm`: their edge counts add.
* `SimpleGraph.subgraphInduceEquiv`: subgraphs of the induced graph `G.induce s` are the subgraphs
  of `G` whose vertices lie in `s`.
-/

public section

namespace SimpleGraph.Subgraph

variable {V W : Type*}

/-- Mapping a subgraph along an injective graph homomorphism preserves its edge-set extended
cardinality `Set.encard` in `ℕ∞`. -/
theorem encard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (M : G.Subgraph) :
    (M.map f).edgeSet.encard = M.edgeSet.encard := by
  rw [Subgraph.edgeSet_map, (Sym2.map.injective hf).encard_image]

/-- Mapping a subgraph along an injective graph homomorphism preserves the `Set.ncard` of its edge
set. -/
theorem ncard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (M : G.Subgraph) :
    (M.map f).edgeSet.ncard = M.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hf)]

end SimpleGraph.Subgraph

namespace SimpleGraph

variable {V W : Type*}

/-- Subgraphs of the disjoint sum `G ⊕g H` correspond to pairs of subgraphs of `G` and `H`: a
subgraph is sent to its preimages along the two inclusions, and a pair to the union of its
images. -/
@[expose, simps]
def subgraphSumEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).Subgraph ≃ G.Subgraph × H.Subgraph where
  toFun M := (M.comap Embedding.sumInl.toHom, M.comap Embedding.sumInr.toHom)
  invFun A := A.1.map Embedding.sumInl.toHom ⊔ A.2.map Embedding.sumInr.toHom
  left_inv M := by
    ext x
    · cases x <;> simp
    · rename_i y
      have := @M.adj_sub x y
      cases x <;> cases y <;> simp_all [Relation.Map]
  right_inv A := by
    obtain ⟨A, B⟩ := A
    ext x
    · simp
    · simpa [Relation.Map] using @A.adj_sub x
    · simp
    · simpa [Relation.Map] using @B.adj_sub x

/-- The number of edges of the subgraph of `G ⊕g H` assembled from subgraphs `A` of `G` and `B` of
`H` with finitely many edges is the sum of their numbers of edges. -/
theorem ncard_edgeSet_subgraphSumEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W}
    {A : G.Subgraph} {B : H.Subgraph} (hA : A.edgeSet.Finite) (hB : B.edgeSet.Finite) :
    ((G.subgraphSumEquiv H).symm (A, B)).edgeSet.ncard = A.edgeSet.ncard + B.edgeSet.ncard := by
  have hA' : (A.map (Embedding.sumInl (H := H)).toHom).edgeSet.Finite := by
    rw [Subgraph.edgeSet_map]
    exact hA.image _
  have hB' : (B.map (Embedding.sumInr (G := G)).toHom).edgeSet.Finite := by
    rw [Subgraph.edgeSet_map]
    exact hB.image _
  rw [subgraphSumEquiv_symm_apply, Subgraph.edgeSet_sup, Set.ncard_union_eq ?_ hA' hB',
    Subgraph.ncard_edgeSet_map _ Sum.inl_injective, Subgraph.ncard_edgeSet_map _ Sum.inr_injective]
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map, Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩ ⟨f, -, h⟩
  induction e using Sym2.ind
  induction f using Sym2.ind
  simp at h

/-- Subgraphs of the induced graph `G.induce s` correspond to the subgraphs of `G` whose vertices
lie in `s`, by mapping along the inclusion `G.induce s ↪g G`. -/
@[expose, simps]
def subgraphInduceEquiv (G : SimpleGraph V) (s : Set V) :
    (G.induce s).Subgraph ≃ {M : G.Subgraph // M.verts ⊆ s} where
  toFun M := ⟨M.map (Embedding.induce s).toHom, by rintro _ ⟨v, -, rfl⟩; exact v.property⟩
  invFun M := M.val.comap (Embedding.induce s).toHom
  left_inv M := by
    ext v
    · simp
    · simpa [Relation.Map] using fun h ↦ M.adj_sub h
  right_inv M := by
    ext v w
    · simpa using fun h ↦ M.property h
    · simp only [Subgraph.map_adj, Subgraph.comap_adj, Relation.Map]
      refine ⟨?_, fun h ↦ ⟨⟨v, M.property (M.val.edge_vert h)⟩,
        ⟨w, M.property (M.val.edge_vert h.symm)⟩, ⟨M.val.adj_sub h, h⟩, rfl, rfl⟩⟩
      rintro ⟨_, _, ⟨-, h⟩, rfl, rfl⟩
      exact h

end SimpleGraph
