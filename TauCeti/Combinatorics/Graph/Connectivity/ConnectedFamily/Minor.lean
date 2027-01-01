/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.ConnectedFamily
public import TauCeti.Combinatorics.SimpleGraph.Minor.Basic

/-!
# Connected families and minors

The quotient graphs of the connected families of a multigraph `G` are, up to adding edges, exactly
the minors of the simple graph `G^s` underlying `G` on finite vertex types: the members of a
connected family are the branch sets of a minor model of its quotient graph, and the branch sets of
a minor model of a simple graph `H` on a finite type form a connected family whose quotient graph
receives a bijective homomorphism from `H`.

## Main definitions

* `Graph.IsConnectedFamily.minorModel`: the minor model of the quotient graph of a connected family,
  with the members as branch sets.

## Main results

* `Graph.IsConnectedFamily.isMinor_quotientGraph`: the quotient graph of a connected family is a
  minor of the simplification.
* `Graph.exists_isConnectedFamily_of_minorModel`: for `H` on a finite type, the branch sets of a
  minor model of `H` form a connected family, and sending each vertex of `H` to its branch set is a
  bijective homomorphism from `H` to the quotient graph.
* `Graph.exists_isConnectedFamily_of_isMinor`: a simple graph `H` on a finite type that is a minor
  of the simplification receives a bijective homomorphism to the quotient graph of some connected
  family.
* `Graph.isMinor_toSimpleGraph_iff_exists_isConnectedFamily`: the minors of the simplification on
  finite types are, up to isomorphism, the spanning subgraphs of the quotient graphs of connected
  families.
* `Graph.isMinor_completeGraph_iff_exists_isConnectedFamily`: `G^s` has a `K_t` minor if and only
  if some connected family with `t` members has a complete quotient graph.
-/

public section

open Set

namespace Graph

variable {V E W : Type*} {G : Graph V E} {S : Finset (Set V)}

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

/-- The branch sets of a minor model `M` of a simple graph `H` on a finite type in the
simplification of `G`, read as sets of vertices of `G`, form a connected family of `G`, and sending
each vertex of `H` to its branch set is a bijective homomorphism from `H` to the quotient graph. So
`H` is the quotient graph with some edges deleted. -/
theorem exists_isConnectedFamily_of_minorModel [Finite W] {H : SimpleGraph W}
    (M : G.toSimpleGraph.MinorModel H) :
    ∃ S : Finset (Set V), G.IsConnectedFamily S ∧ ∃ f : H →g G.quotientGraph S,
      Function.Bijective f ∧ ∀ w, (f w : Set V) = Subtype.val '' M.branch w := by
  classical
  have := Fintype.ofFinite W
  -- The branch sets, read as sets of vertices of `G`.
  let b : W → Set V := fun w ↦ Subtype.val '' M.branch w
  have hbinj : Function.Injective b := fun w w' hww' ↦ by
    have h : M.branch w = M.branch w' := Subtype.val_injective.image_injective hww'
    obtain ⟨x, hx⟩ := M.nonempty_branch w
    exact M.eq_of_mem_branch hx (h ▸ hx)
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
    refine ⟨⟨f, fun {w w'} hww' ↦ ?_⟩, ⟨fun w w' hww' ↦ hbinj (congrArg Subtype.val hww'), ?_⟩,
      fun w ↦ rfl⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj w w' hww'
      refine quotientGraph_adj.mpr ⟨fun h ↦ hww'.ne (hbinj (congrArg Subtype.val h)),
        x, mem_image_of_mem _ hx, y, mem_image_of_mem _ hy, (toSimpleGraph_adj _ _ _).mp hxy |>.2⟩
    · rintro ⟨A, hA⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨w, rfl⟩

/-- If a simple graph `H` on a finite type is a minor of the simplification of `G`, then some
connected family of `G` has a quotient graph that receives a bijective homomorphism from `H`; so
`H` is, up to isomorphism, that quotient graph with some edges deleted. For the family of branch
sets of a given minor model, see `Graph.exists_isConnectedFamily_of_minorModel`. -/
theorem exists_isConnectedFamily_of_isMinor [Finite W] {H : SimpleGraph W}
    (h : G.toSimpleGraph.IsMinor H) :
    ∃ S : Finset (Set V), G.IsConnectedFamily S ∧
      ∃ f : H →g G.quotientGraph S, Function.Bijective f := by
  obtain ⟨M⟩ := SimpleGraph.isMinor_iff_nonempty.mp h
  obtain ⟨S, hS, f, hf, -⟩ := exists_isConnectedFamily_of_minorModel M
  exact ⟨S, hS, f, hf⟩

/-- **Minors and connected families.** A simple graph `H` on a finite type is a minor of the
simplification of `G` if and only if it is, up to relabelling its vertices, a spanning subgraph of
the quotient graph of a connected family. -/
theorem isMinor_toSimpleGraph_iff_exists_isConnectedFamily [Finite W] {H : SimpleGraph W} :
    G.toSimpleGraph.IsMinor H ↔ ∃ S : Finset (Set V), G.IsConnectedFamily S ∧
      ∃ f : H →g G.quotientGraph S, Function.Bijective f :=
  ⟨exists_isConnectedFamily_of_isMinor, fun ⟨_, hS, f, hf⟩ ↦
    hS.isMinor_quotientGraph.trans (.of_injective f hf.injective)⟩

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
