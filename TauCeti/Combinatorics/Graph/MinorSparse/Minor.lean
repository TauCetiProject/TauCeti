/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.MinorSparse.Basic
public import TauCeti.Combinatorics.SimpleGraph.Minor
import TauCeti.Combinatorics.Graph.Delete

/-!
# The minor form of minor-sparsity

A multigraph `G` is `(c, k)`-minor-sparse when the quotient graph of every connected family of
vertex sets, on `s` members, has at most `c (s + k)` edges. This file shows that the quotient graphs
of connected families are, up to adding edges, exactly the minors of the simple graph `G^s`
underlying `G`: the members of a connected family are the branch sets of a minor model of its
quotient graph, and the branch sets of a minor model of `H` form a connected family whose quotient
graph contains a copy of `H` on the same vertices. Hence `G` is `(c, k)`-minor-sparse if and only if
every simple graph `H` on a finite type `W` that is a minor of `G^s` has at most `c (|W| + k)`
edges.

So minor-sparsity depends only on which simple graphs are minors of `G^s`. It passes to every
multigraph whose simplification is a minor of `G^s`, in particular to the multigraph read from a
minor of `G^s`, and it is invariant under isomorphisms of simplifications and of multigraphs.

## Main results

* `Graph.IsConnectedFamily.isMinor_quotientGraph`: the quotient graph of a connected family is a
  minor of the simplification, with the members as branch sets.
* `Graph.exists_isConnectedFamily_of_isMinor`: the branch sets of a minor model of `H` form a
  connected family whose quotient graph receives a bijective homomorphism from `H`.
* `Graph.isMinorSparse_iff_forall_isMinor`: **the minor form of minor-sparsity**.
* `Graph.IsMinorSparse.of_isMinor`: minor-sparsity passes to every multigraph whose simplification
  is a minor of the simplification of `G`.
* `Graph.IsMinorSparse.ofSimpleGraph`: a minor `H` of the simplification of a `(c, k)`-minor-sparse
  multigraph, read as a multigraph, is `(c, k)`-minor-sparse.
* `Graph.isMinorSparse_ofSimpleGraph_toSimpleGraph_iff`, `Graph.isMinorSparse_iff_of_iso`,
  `Graph.Iso.isMinorSparse_iff`: minor-sparsity depends only on the simplification, up to
  isomorphism.
* `Graph.isMinor_completeGraph_iff_exists_isConnectedFamily`: `G^s` has a `K_t` minor if and only
  if some connected family with `t` members has a complete quotient graph.
-/

public section

open Set

universe u

namespace Graph

variable {V : Type u} {E V' E' W : Type*} {G : Graph V E} {G' : Graph V' E'} {S : Finset (Set V)}
  {c k : ℝ}

/-- A set `A` of vertices of `G` induces a connected multigraph if and only if it induces a
connected subgraph of the simplification of `G`. -/
theorem connected_induce_iff_connected_toSimpleGraph_induce {A : Set V} (hA : A ⊆ V(G)) :
    (G.induce A).Connected ↔ (G.toSimpleGraph.induce (Subtype.val ⁻¹' A)).Connected := by
  rw [connected_iff_toSimpleGraph_connected]
  exact (G.toSimpleGraphInduceIso A hA).connected_iff

/-- The minor model of the quotient graph of a connected family `S` in the simplification of `G`:
the branch set of a member `A` of `S` is `A` itself, read as a set of vertices of `G`. -/
def IsConnectedFamily.minorModel (hS : G.IsConnectedFamily S) :
    G.toSimpleGraph.MinorModel (G.quotientGraph S) where
  branch A := Subtype.val ⁻¹' (A : Set V)
  pairwise_disjoint A B hAB :=
    (hS.pairwiseDisjoint A.property B.property (Subtype.coe_injective.ne hAB)).preimage _
  connected A := (connected_induce_iff_connected_toSimpleGraph_induce
    (hS.subset_vertexSet A A.property)).mp (hS.connected A A.property)
  exists_adj A B hAB := by
    obtain ⟨hne, x, hx, y, hy, hxy⟩ := quotientGraph_adj.mp hAB
    refine ⟨⟨x, hS.subset_vertexSet A A.property hx⟩, hx,
      ⟨y, hS.subset_vertexSet B B.property hy⟩, hy, ?_, hxy⟩
    rintro ⟨⟩
    exact (hS.pairwiseDisjoint A.property B.property (Subtype.coe_injective.ne hne)).ne_of_mem
      hx hy rfl

/-- The branch set of a member `A` in the minor model of a quotient graph is `A` itself. -/
@[simp]
theorem IsConnectedFamily.minorModel_branch (hS : G.IsConnectedFamily S) (A : S) :
    hS.minorModel.branch A = Subtype.val ⁻¹' (A : Set V) :=
  (rfl)

/-- The quotient graph of a connected family is a minor of the simplification. -/
theorem IsConnectedFamily.isMinor_quotientGraph (hS : G.IsConnectedFamily S) :
    G.toSimpleGraph.IsMinor (G.quotientGraph S) :=
  hS.minorModel.isMinor

/-- The branch sets of a minor model of a simple graph `H` on a finite type in the simplification of
`G` form a connected family of `G`, and matching each vertex of `H` with its branch set is a
bijective homomorphism from `H` to the quotient graph. So `H` is the quotient graph with some edges
deleted. -/
theorem exists_isConnectedFamily_of_isMinor [Finite W] {H : SimpleGraph W}
    (h : G.toSimpleGraph.IsMinor H) :
    ∃ S : Finset (Set V), G.IsConnectedFamily S ∧
      ∃ f : H →g G.quotientGraph S, Function.Bijective f := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨M⟩ := SimpleGraph.isMinor_iff_nonempty.mp h
  -- The branch sets, read as sets of vertices of `G`.
  let b : W → Set V := fun w ↦ Subtype.val '' M.branch w
  have hbinj : Function.Injective b := fun w w' hww' ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_coe_sort.mp (M.connected w).nonempty
    have hx' : (x : V) ∈ b w' := hww' ▸ mem_image_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := hx'
    exact (M.pairwise_disjoint hne).ne_of_mem hx hy (Subtype.ext hyx.symm)
  refine ⟨Finset.univ.image b, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ hA _ hB hAB
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp hB
    exact (disjoint_image_iff Subtype.val_injective).mpr
      (M.pairwise_disjoint fun h ↦ hAB (congrArg b h))
  · rintro _ hA
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA
    exact Subtype.coe_image_subset _ _
  · rintro _ hA
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA
    rw [connected_induce_iff_connected_toSimpleGraph_induce (Subtype.coe_image_subset _ _),
      preimage_image_eq _ Subtype.val_injective]
    exact M.connected w
  · let f : W → Finset.univ.image b := fun w ↦ ⟨b w, Finset.mem_image_of_mem b (Finset.mem_univ w)⟩
    refine ⟨⟨f, fun {w w'} hww' ↦ ?_⟩, fun w w' hww' ↦ hbinj (congrArg Subtype.val hww'), ?_⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj w w' hww'
      refine quotientGraph_adj.mpr ⟨fun h ↦ hww'.ne (hbinj (congrArg Subtype.val h)),
        x, mem_image_of_mem _ hx, y, mem_image_of_mem _ hy, (toSimpleGraph_adj _ _ _).mp hxy |>.2⟩
    · rintro ⟨A, hA⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨w, rfl⟩

/-- The number of edges of a minor `H` on a finite type `W` of the simplification of a
`(c, k)`-minor-sparse multigraph is at most `c (|W| + k)`. -/
theorem IsMinorSparse.ncard_edgeSet_le_of_isMinor (hG : G.IsMinorSparse c k) [Finite W]
    {H : SimpleGraph W} (h : G.toSimpleGraph.IsMinor H) :
    (H.edgeSet.ncard : ℝ) ≤ c * (Nat.card W + k) := by
  obtain ⟨S, hS, f, hf⟩ := exists_isConnectedFamily_of_isMinor h
  have hedge : H.edgeSet.ncard ≤ (G.quotientGraph S).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ (SimpleGraph.Hom.mapEdgeSet.injective f hf.injective)
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_finsetCard]
  exact (Nat.cast_le.mpr hedge).trans (isMinorSparse_iff.mp hG S hS)

/-- **The minor form of minor-sparsity.** A multigraph `G` is `(c, k)`-minor-sparse if and only if
every simple graph `H` on a finite type `W` that is a minor of the simplification of `G` has at most
`c (|W| + k)` edges. The types `W` range over the universe of the vertex type of `G`, which contains
the quotient graphs. -/
theorem isMinorSparse_iff_forall_isMinor :
    G.IsMinorSparse c k ↔ ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      G.toSimpleGraph.IsMinor H → (H.edgeSet.ncard : ℝ) ≤ c * (Nat.card W + k) := by
  refine ⟨fun hG W _ H h ↦ hG.ncard_edgeSet_le_of_isMinor h, fun h ↦ isMinorSparse_iff.mpr
    fun S hS ↦ ?_⟩
  simpa [Nat.card_eq_finsetCard] using h S (G.quotientGraph S) hS.isMinor_quotientGraph

/-- Minor-sparsity passes from `G` to every multigraph `G'` whose simplification is a minor of the
simplification of `G`. -/
theorem IsMinorSparse.of_isMinor (hG : G.IsMinorSparse c k)
    (h : G.toSimpleGraph.IsMinor G'.toSimpleGraph) : G'.IsMinorSparse c k :=
  isMinorSparse_iff.mpr fun S hS ↦ by
    simpa [Nat.card_eq_finsetCard] using
      hG.ncard_edgeSet_le_of_isMinor (h.trans hS.isMinor_quotientGraph)

/-- **Closure under minors.** A minor `H` of the simplification of a `(c, k)`-minor-sparse
multigraph, read as a multigraph, is `(c, k)`-minor-sparse. -/
theorem IsMinorSparse.ofSimpleGraph (hG : G.IsMinorSparse c k) {H : SimpleGraph W}
    (h : G.toSimpleGraph.IsMinor H) : (Graph.ofSimpleGraph H).IsMinorSparse c k :=
  hG.of_isMinor <| h.trans <| .of_injective (toSimpleGraphOfSimpleGraphIso H).toHom
    (toSimpleGraphOfSimpleGraphIso H).injective

/-- Minor-sparsity is invariant under isomorphisms of simplifications. -/
theorem isMinorSparse_iff_of_iso (e : G.toSimpleGraph ≃g G'.toSimpleGraph) :
    G.IsMinorSparse c k ↔ G'.IsMinorSparse c k :=
  ⟨fun hG ↦ hG.of_isMinor (.of_injective e.symm.toHom e.symm.injective),
    fun hG' ↦ hG'.of_isMinor (.of_injective e.toHom e.injective)⟩

/-- A multigraph is `(c, k)`-minor-sparse if and only if its simplification, read as a multigraph,
is. -/
@[simp]
theorem isMinorSparse_ofSimpleGraph_toSimpleGraph_iff :
    (Graph.ofSimpleGraph G.toSimpleGraph).IsMinorSparse c k ↔ G.IsMinorSparse c k :=
  isMinorSparse_iff_of_iso (toSimpleGraphOfSimpleGraphIso G.toSimpleGraph)

/-- Minor-sparsity is invariant under isomorphisms of multigraphs. -/
theorem Iso.isMinorSparse_iff (f : Iso G G') : G.IsMinorSparse c k ↔ G'.IsMinorSparse c k :=
  isMinorSparse_iff_of_iso f.toSimpleGraphIso

/-- **Complete minors.** The simplification of `G` has a `K_t` minor if and only if some connected
family of `G` with `t` members has a complete quotient graph. -/
theorem isMinor_completeGraph_iff_exists_isConnectedFamily {t : ℕ} :
    G.toSimpleGraph.IsMinor (SimpleGraph.completeGraph (Fin t)) ↔
      ∃ S : Finset (Set V), G.IsConnectedFamily S ∧ S.card = t ∧ G.quotientGraph S = ⊤ := by
  constructor
  · intro h
    obtain ⟨S, hS, f, hf⟩ := exists_isConnectedFamily_of_isMinor h
    refine ⟨S, hS, by simpa [Nat.card_eq_finsetCard] using (Nat.card_eq_of_bijective f hf).symm,
      eq_top_iff.mpr fun A B hAB ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hf.surjective A
    obtain ⟨b, rfl⟩ := hf.surjective B
    exact f.map_adj (ne_of_apply_ne f hAB)
  · rintro ⟨S, hS, hcard, hQ⟩
    have hK := hS.isMinor_quotientGraph
    rw [hQ] at hK
    exact hK.trans (.of_injective
      (SimpleGraph.Embedding.completeGraph (S.equivFinOfCardEq hcard).symm.toEmbedding).toHom
      (S.equivFinOfCardEq hcard).symm.injective)

end Graph
