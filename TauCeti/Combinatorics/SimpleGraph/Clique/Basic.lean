/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Cliques: vertices lying in them, enumerated cliques and edges

Facts about cliques missing from Mathlib's clique API.

A vertex lies in a triangle exactly when it has two adjacent neighbours, so a graph has no triangle
exactly when no two neighbours of a vertex are adjacent, and a copy of a graph
(an injective homomorphism, such as an isomorphism) maps `n`-cliques to `n`-cliques, so that
lying in an `n`-clique is an isomorphism invariant of a vertex. Such invariants let an isomorphism
of graphs be recognised to respect a distinguished set of vertices, for instance the vertices of
gadgets attached to a graph. Dually, every graph homomorphism pulls cocliques back to cocliques.

The range of an injective family of vertices is a clique exactly when the family is pairwise
adjacent, which turns a statement about a clique enumerated by an index type into one about its
members. On a finite vertex type, summing a constant over the `k`-sets of vertices that are cliques
counts the `k`-cliques, and the `2`-cliques are the edges: there are as many of them as edges.
These are used to count the principal minors of an adjacency matrix.

## Main results

* `SimpleGraph.isIndepSet_fromRel_iff`: independence in `SimpleGraph.fromRel r` is pairwise
  avoidance of `r`.
* `SimpleGraph.induce_eq_bot_iff`: an induced graph has no edges exactly when its vertex set is
  independent.
* `SimpleGraph.exists_isNIndepSet_induce_iff` relates independent sets of a given size in
  an induced graph to those contained in its vertex set.
* `SimpleGraph.isClique_compl_comap_compl_iff` characterizes cliques in the complement of a
  pullback of the complement by their images in the original graph.
* `SimpleGraph.isClique_range_iff_pairwise`: the range of an injective family is a clique exactly
  when its members are pairwise adjacent.
* `SimpleGraph.sum_powersetCard_ite_isClique`: summing a constant over the `k`-sets of vertices
  that are cliques counts the `k`-cliques.
* `SimpleGraph.card_cliqueFinset_two`: a finite graph has as many `2`-cliques as edges.
* `SimpleGraph.exists_isNClique_three_mem_iff`: a vertex lies in a triangle exactly when it has
  two adjacent neighbours.
* `SimpleGraph.cliqueFree_three_iff`: a graph has no triangle exactly when no two neighbours of a
  vertex are adjacent.
* `SimpleGraph.IsIndepSet.sum_degree_le_card_edgeFinset`: in a locally finite graph with finitely
  many edges, the degrees of the vertices of a finite independent set sum to at most the number of
  edges.
* `SimpleGraph.IsIndepSet.degree_le_card_of_compl`: a vertex outside a finite set `s` whose
  complement is independent has degree at most `#s`.
* `SimpleGraph.IsNClique.map_copy`: a copy of a graph, for instance a graph isomorphism, maps
  `n`-cliques to `n`-cliques.
* `SimpleGraph.Hom.isIndepSet_preimage`: a graph homomorphism pulls cocliques (independent sets)
  back to cocliques.
* `SimpleGraph.isClique_fromRel_iff`: the cliques of the graph `SimpleGraph.fromRel r` of a
  relation are the chains of `r`.
* `SimpleGraph.Iso.exists_isNClique_mem_iff`: a graph isomorphism maps the vertices lying in an
  `n`-clique to the vertices lying in an `n`-clique.
* `SimpleGraph.cliqueNum_congr`, `SimpleGraph.indepNum_congr`: isomorphic graphs have the same
  clique number and the same independence number.
* `SimpleGraph.indepNum_pos`: a nonempty finite graph has positive independence number, and
  `SimpleGraph.indepNum_of_isEmpty`: the graph on the empty vertex type has independence number `0`.
* `SimpleGraph.indepNum_top`: a complete graph on a nonempty vertex type, finite or infinite, has
  independence number `1`.
* `SimpleGraph.Hom.injOn_of_isClique`, `SimpleGraph.Hom.isClique_image`: a graph homomorphism is
  injective on each clique and maps it to a clique.
* `SimpleGraph.Hom.isNClique_image`: a graph homomorphism maps an `n`-clique to an `n`-clique.
* `SimpleGraph.CliqueFree.of_hom`: a graph homomorphism pulls back the absence of `n`-cliques.
* `SimpleGraph.Hom.cliqueNum_le`: a graph homomorphism to a graph with bounded cliques does not
  lower the clique number.
* `SimpleGraph.cliqueNum_eq_of_hom_of_hom`: homomorphically equivalent graphs have the same clique
  number.
* `SimpleGraph.IsClique.card_sub_one_le_degree`: a vertex of a finite clique `s` has degree at
  least `#s - 1`.
* `SimpleGraph.IsIndepSet.encard_le_indepNum`: on a finite vertex type, the extended cardinality
  of an independent set is at most the independence number.
* `SimpleGraph.IsIndepSet.card_add_one_le_indepNum`: on a finite vertex type, an independent finset
  of vertices, together with a vertex outside it and adjacent to none of its vertices, bounds the
  independence number from below.
* `SimpleGraph.isIndepSet_iff_disjoint_edgeFinset_sym2`: a finset of vertices is independent
  exactly when no edge has both ends in it.
* `SimpleGraph.isClique_iff_filter_sym2_subset_edgeSet`: a finset of vertices is a clique exactly
  when every pair of distinct vertices of it is an edge.
* `SimpleGraph.exists_adj_of_not_isIndepSet`: a set of vertices that is not independent contains
  two adjacent vertices.
* `SimpleGraph.CliqueFree.cliqueNum_lt`: a graph without `n`-cliques has clique number less than
  `n`.
* `SimpleGraph.IsClique.not_isClique_iff_of_sup_edge`: for distinct vertices `u` and `v` that are
  not adjacent in `G`, a clique of `G ⊔ edge u v` fails to be a clique of `G` exactly when it
  contains `u` and `v`.
* `SimpleGraph.maximal_isClique_sup_edge_and_not_isClique_iff`: for such `u` and `v`, if a clique
  `K` of `G ⊔ edge u v` contains every clique of `G ⊔ edge u v` through `u` and `v`, it is the only
  maximal clique of `G ⊔ edge u v` that is not a clique of `G`.
-/

public section

namespace SimpleGraph

open scoped Finset

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {r : V → V → Prop} {s : Set V}

/-- A set is independent in `SimpleGraph.fromRel r` exactly when no distinct
ordered pair of its vertices satisfies `r`. -/
theorem isIndepSet_fromRel_iff (r : V → V → Prop) (S : Set V) :
    (fromRel r).IsIndepSet S ↔ S.Pairwise (fun x y ↦ ¬ r x y) := by
  simp only [isIndepSet_iff, fromRel_adj]
  constructor
  · intro h x hx y hy hne hxy
    exact h hx hy hne ⟨hne, Or.inl hxy⟩
  · intro h x hx y hy hne hadj
    exact hadj.2.elim (h hx hy hne) (h hy hx hne.symm)

/-- The graph induced on `s` has no edges exactly when `s` is independent. -/
@[simp]
theorem induce_eq_bot_iff : G.induce s = ⊥ ↔ G.IsIndepSet s := by
  rw [← isClique_compl, ← induce_eq_top, induce_compl, compl_eq_top]

/-- The graph induced on `u` has an independent set of size `n` exactly when the original
graph has an independent set of size `n` contained in `u`. -/
theorem exists_isNIndepSet_induce_iff (G : SimpleGraph V) (u : Set V) (n : ℕ) :
    (∃ s : Finset u, (G.induce u).IsNIndepSet n s) ↔
      ∃ s : Finset V, (s : Set V) ⊆ u ∧ G.IsNIndepSet n s := by
  -- An independent set of size `n` witnesses failure of clique-freeness in the complement.
  simpa only [CliqueFree, induce_compl, isNClique_compl, not_forall, not_not,
    CliqueFreeOn, exists_prop] using not_congr (Gᶜ.cliqueFree_induce_iff u n)

/-- The clique number of the graph induced on `s` is attained by a clique of `G`
contained in `s`. -/
theorem exists_isClique_subset_ncard_eq_cliqueNum_induce (G : SimpleGraph V) (s : Set V) :
    ∃ K : Set V, K ⊆ s ∧ G.IsClique K ∧ K.ncard = (G.induce s).cliqueNum := by
  obtain ⟨L, hL⟩ := (G.induce s).exists_isNClique_cliqueNum
  refine ⟨Subtype.val '' (L : Set s), Subtype.coe_image_subset _ _,
    isClique_induce_iff.mp hL.isClique, ?_⟩
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hL.card_eq]

/-- A set is a clique in the complement of the pullback of the complement exactly when
its image is a clique in the original graph. -/
theorem isClique_compl_comap_compl_iff {W : Type*} {f : W → V} {s : Set W} :
    (Gᶜ.comap f)ᶜ.IsClique s ↔ G.IsClique (f '' s) := by
  constructor
  · intro hs
    rw [← isIndepSet_compl G]
    exact Set.Pairwise.image fun a ha b hb hab ↦ ((compl_adj ..).1 (hs ha hb hab)).2
  · intro hs a ha b hb hab
    exact (compl_comap_compl_adj G).mpr ⟨hab, or_iff_not_imp_left.mpr
      (hs (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))⟩

/-- A vertex lies in a triangle exactly when it has two adjacent neighbours. -/
theorem exists_isNClique_three_mem_iff {v : V} :
    (∃ s, G.IsNClique 3 s ∧ v ∈ s) ↔ ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
  classical
  constructor
  · rintro ⟨s, hs, hv⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨b, c, hab, hac, hbc⟩
    · exact ⟨a, c, hab.symm, hbc, hac⟩
    · exact ⟨a, b, hac.symm, hbc.symm, hab⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨{v, a, b}, is3Clique_triple_iff.2 ⟨ha, hb, hab⟩, Finset.mem_insert_self _ _⟩

/-- A graph has no triangle exactly when no two neighbours of a vertex are adjacent. -/
theorem cliqueFree_three_iff :
    G.CliqueFree 3 ↔ ∀ a b, G.Adj a b → ∀ c, G.Adj a c → ¬G.Adj b c := by
  classical
  refine ⟨fun h a b hab c hac hbc ↦ h _ (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩), fun h s hs ↦ ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
  exact h a b hab c hac hbc

/-- A graph homomorphism is injective on each clique. -/
theorem Hom.injOn_of_isClique (f : G →g G') {s : Set V} (hs : G.IsClique s) : Set.InjOn f s :=
  fun _ hu _ hv huv ↦ by_contra fun h ↦ (f.map_adj (hs hu hv h)).ne huv

/-- A graph homomorphism maps a clique to a clique. -/
theorem Hom.isClique_image (f : G →g G') {s : Set V} (hs : G.IsClique s) :
    G'.IsClique (f '' s) :=
  Set.Pairwise.image fun _ hu _ hv huv ↦ f.map_adj (hs hu hv huv)

/-- A graph homomorphism maps an `n`-clique to an `n`-clique: it is injective on the clique. -/
theorem Hom.isNClique_image [DecidableEq W] (f : G →g G') {n : ℕ} {s : Finset V}
    (hs : G.IsNClique n s) : G'.IsNClique n (s.image f) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_image]
    exact f.isClique_image hs.isClique
  · rw [Finset.card_image_of_injOn (f.injOn_of_isClique hs.isClique), hs.card_eq]

/-- A graph homomorphism pulls back the absence of `n`-cliques: it maps an `n`-clique to an
`n`-clique. -/
theorem CliqueFree.of_hom {n : ℕ} (f : G →g G') (h : G'.CliqueFree n) : G.CliqueFree n := by
  classical
  exact fun t ht ↦ h _ (f.isNClique_image ht)

/-- A graph homomorphism into a graph with bounded cliques does not lower the clique number: it
maps a maximum clique to a clique of the same size. A finite graph on `n` vertices has no clique
with `n + 1` vertices (`SimpleGraph.cliqueFree_of_card_lt`). -/
theorem Hom.cliqueNum_le (f : G →g G') (h : ∃ n, G'.CliqueFree n) :
    G.cliqueNum ≤ G'.cliqueNum := by
  classical
  obtain ⟨n, hn⟩ := h
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact le_csSup ⟨n, fun m ⟨t, ht⟩ ↦ le_of_not_gt fun hlt ↦ hn.mono hlt.le t ht⟩
    ⟨_, f.isNClique_image hs⟩

/-- Homomorphically equivalent graphs have the same clique number. When their clique sizes are
unbounded, both clique numbers are `0`. -/
theorem cliqueNum_eq_of_hom_of_hom (f : G →g G') (g : G' →g G) : G.cliqueNum = G'.cliqueNum := by
  by_cases h : ∃ n, G'.CliqueFree n
  · obtain ⟨n, hn⟩ := h
    exact le_antisymm (f.cliqueNum_le ⟨n, hn⟩) (g.cliqueNum_le ⟨n, hn.of_hom f⟩)
  -- otherwise neither graph has bounded clique sizes, as `g` pulls back a bound from `G` to `G'`
  have hG : ¬BddAbove {n | ∃ s, G.IsNClique n s} := fun ⟨b, hb⟩ =>
    h ⟨b + 1, CliqueFree.of_hom g fun t ht => absurd (hb ⟨t, ht⟩) (by omega)⟩
  have hG' : ¬BddAbove {n | ∃ s, G'.IsNClique n s} := fun ⟨b, hb⟩ =>
    h ⟨b + 1, fun t ht => absurd (hb ⟨t, ht⟩) (by omega)⟩
  rw [cliqueNum, cliqueNum, Nat.sSup_of_not_bddAbove hG, Nat.sSup_of_not_bddAbove hG']

/-- A copy of `G` in `G'`, that is an injective graph homomorphism, maps `n`-cliques to
`n`-cliques. -/
theorem IsNClique.map_copy {n : ℕ} {s : Finset V} (hs : G.IsNClique n s) (f : Copy G G') :
    G'.IsNClique n (s.map f.toEmbedding) := by
  refine ⟨?_, by simp [hs.card_eq]⟩
  rw [Finset.coe_map]
  exact f.toHom.isClique_image hs.isClique

/-- A graph homomorphism pulls cocliques back to cocliques. -/
theorem Hom.isIndepSet_preimage (f : G →g G') {s : Set W} (hs : G'.IsIndepSet s) :
    G.IsIndepSet (f ⁻¹' s) :=
  fun _ hx _ hy _ hadj ↦ hs hx hy (f.map_adj hadj).ne (f.map_adj hadj)

/-- A set of vertices is a clique in the graph of a relation exactly when it is a chain of the
relation. -/
theorem isClique_fromRel_iff : (fromRel r).IsClique s ↔ IsChain r s := by
  rw [isClique_iff]
  exact ⟨fun h _ ha _ hb hab ↦ ((fromRel_adj ..).1 (h ha hb hab)).2,
    fun h _ ha _ hb hab ↦ (fromRel_adj ..).2 ⟨hab, h ha hb hab⟩⟩

/-- A graph isomorphism maps the vertices lying in an `n`-clique to the vertices lying in an
`n`-clique. -/
theorem Iso.exists_isNClique_mem_iff (ψ : G ≃g G') {n : ℕ} {v : V} :
    (∃ s, G'.IsNClique n s ∧ ψ v ∈ s) ↔ ∃ s, G.IsNClique n s ∧ v ∈ s :=
  ⟨fun ⟨_, hs, hv⟩ ↦
      ⟨_, hs.map_copy ψ.symm.toCopy, Finset.mem_map.2 ⟨_, hv, ψ.symm_apply_apply v⟩⟩,
    fun ⟨_, hs, hv⟩ ↦ ⟨_, hs.map_copy ψ.toCopy, Finset.mem_map_of_mem _ hv⟩⟩

/-- Isomorphic graphs have the same clique number. -/
theorem cliqueNum_congr (ψ : G ≃g G') : G.cliqueNum = G'.cliqueNum := by
  simp only [cliqueNum]
  congr 1
  ext n
  exact ⟨fun ⟨_, hs⟩ ↦ ⟨_, hs.map_copy ψ.toCopy⟩, fun ⟨_, hs⟩ ↦ ⟨_, hs.map_copy ψ.symm.toCopy⟩⟩

/-- An edge in a graph on a finite vertex type gives a clique number of at least two. -/
theorem Adj.two_le_cliqueNum [Finite V] {u v : V} (h : G.Adj u v) : 2 ≤ G.cliqueNum := by
  have := Fintype.ofFinite V
  have hbot := ne_bot_iff_exists_adj.2 ⟨u, v, h⟩
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 2).1 (cliqueFree_two.not.2 hbot)
  simpa only [completeGraph_eq_top, cliqueNum_top, Nat.card_fin] using
    f.toHom.cliqueNum_le ⟨Fintype.card V + 1, cliqueFree_of_card_lt (Nat.lt_succ_self _)⟩

/-- Isomorphic graphs have the same independence number: an isomorphism of graphs is also one of
their complements, whose clique numbers are the independence numbers. -/
theorem indepNum_congr (ψ : G ≃g G') : G.indepNum = G'.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl, cliqueNum_congr ψ.compl]

/-- A nonempty finite graph has positive independence number. -/
theorem indepNum_pos [Finite V] [Nonempty V] (G : SimpleGraph V) : 0 < G.indepNum := by
  rw [← cliqueNum_compl]
  exact Nat.pos_of_ne_zero Gᶜ.cliqueNum_ne_zero_of_finite

/-- The graph on the empty vertex type has independence number `0`. -/
@[simp]
theorem indepNum_of_isEmpty [IsEmpty V] : G.indepNum = 0 := by
  rw [← cliqueNum_compl, cliqueNum_of_isEmpty]

/-- The independence number of the complete graph on a nonempty vertex type is `1`: its
independent sets have at most one vertex. -/
@[simp]
theorem indepNum_top [Nonempty V] : (⊤ : SimpleGraph V).indepNum = 1 := by
  rw [← cliqueNum_compl, compl_top]
  exact IsGreatest.csSup_eq
    ⟨⟨{Classical.arbitrary V}, isNClique_bot_iff.2 ⟨le_rfl, Finset.card_singleton _⟩⟩,
      fun _ ⟨_, h⟩ ↦ (isNClique_bot_iff.1 h).1⟩

/-- The extended cardinality of an independent set on a finite vertex type is at most
`G.indepNum`. -/
theorem IsIndepSet.encard_le_indepNum [Finite V] {s : Set V} (hs : G.IsIndepSet s) :
    s.encard ≤ (G.indepNum : ℕ∞) := by
  have hfin : s.Finite := Set.toFinite _
  have hi : G.IsIndepSet (hfin.toFinset : Set V) := by
    simpa only [hfin.coe_toFinset] using hs
  rw [hfin.encard_eq_coe_toFinset_card, ENat.natCast_le_natCast]
  exact hi.card_le_indepNum

/-- On a finite vertex type, if a vertex `v` outside an independent finset `t` is adjacent to none
of its vertices, then `#t + 1 ≤ G.indepNum`. -/
theorem IsIndepSet.card_add_one_le_indepNum [Finite V] {t : Finset V} {v : V} (ht : G.IsIndepSet t)
    (hv : v ∉ t) (hvt : ∀ w ∈ t, ¬G.Adj v w) : #t + 1 ≤ G.indepNum := by
  classical
  have hind : G.IsIndepSet (insert v t : Finset V) := by
    rw [Finset.coe_insert, isIndepSet_iff, Set.pairwise_insert]
    exact ⟨ht, fun w hw _ ↦ ⟨hvt w hw, fun h ↦ hvt w hw h.symm⟩⟩
  rw [← Finset.card_insert_of_notMem hv]
  exact hind.card_le_indepNum

/-- A set of vertices that is not independent contains two adjacent vertices. -/
theorem exists_adj_of_not_isIndepSet {s : Set V} (h : ¬G.IsIndepSet s) :
    ∃ v ∈ s, ∃ w ∈ s, G.Adj v w := by
  simp only [isIndepSet_iff, Set.Pairwise, not_forall, not_not] at h
  obtain ⟨v, hv, w, hw, -, hvw⟩ := h
  exact ⟨v, hv, w, hw, hvw⟩

/-- A finset of vertices is independent exactly when no edge of `G` has both ends in it. -/
theorem isIndepSet_iff_disjoint_edgeFinset_sym2 [Fintype G.edgeSet] {s : Finset V} :
    G.IsIndepSet (s : Set V) ↔ Disjoint G.edgeFinset s.sym2 := by
  rw [Finset.disjoint_left]
  refine ⟨fun h e he hes ↦ ?_, fun h a ha b hb _ hadj ↦
    h (mem_edgeFinset.2 hadj) (Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩)⟩
  induction e using Sym2.ind with | _ a b =>
  have hadj : G.Adj a b := mem_edgeFinset.1 he
  rw [Finset.mk_mem_sym2_iff] at hes
  exact h hes.1 hes.2 hadj.ne hadj

/-- A finset of vertices is a clique exactly when every pair of distinct vertices of it is an edge
of `G`. -/
theorem isClique_iff_filter_sym2_subset_edgeSet [DecidableEq V] {s : Finset V} :
    G.IsClique (s : Set V) ↔ (({e ∈ s.sym2 | ¬e.IsDiag} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      G.edgeSet := by
  refine ⟨fun h e he ↦ ?_, fun h a ha b hb hab ↦ (G.mem_edgeSet).1 (h ?_)⟩
  · induction e using Sym2.ind with | _ a b =>
    simp only [Finset.coe_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
      Set.mem_ofPred_eq] at he
    exact h he.1.1 he.1.2 he.2
  · simpa [Finset.mk_mem_sym2_iff] using ⟨⟨ha, hb⟩, hab⟩

/-- In a locally finite graph with finitely many edges, the degrees of the vertices of a finite
independent set sum to at most the number of edges: no edge meets two vertices of an independent
set. -/
theorem IsIndepSet.sum_degree_le_card_edgeFinset [G.LocallyFinite] [Fintype G.edgeSet]
    {s : Finset V} (hs : G.IsIndepSet (s : Set V)) : ∑ u ∈ s, G.degree u ≤ #G.edgeFinset := by
  classical
  simp_rw [← card_incidenceFinset_eq_degree]
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun u _ ↦ G.incidenceFinset_subset u)
  · intro a ha b hb hab
    simpa only [Function.onFun, ← Finset.disjoint_coe, coe_incidenceFinset,
      Set.disjoint_iff_inter_eq_empty] using
      G.incidenceSet_inter_incidenceSet_of_not_adj (hs ha hb hab) hab

/-- A vertex outside a finite set `s` whose complement is independent has degree at most `#s`, since
all its neighbours lie in `s`. -/
theorem IsIndepSet.degree_le_card_of_compl {s : Finset V} (hs : G.IsIndepSet (s : Set V)ᶜ) {v : V}
    (hv : v ∉ s) [Fintype (G.neighborSet v)] : G.degree v ≤ #s := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw ↦ by_contra fun hws ↦ ?_
  have hvw := (G.mem_neighborFinset v w).1 hw
  exact hs (by simpa using hv) (by simpa using hws) hvw.ne hvw

/-- A vertex of a finite clique `s` is adjacent to the other vertices of `s`, so its degree is at
least `#s - 1`. -/
theorem IsClique.card_sub_one_le_degree {s : Finset V} (hs : G.IsClique (s : Set V)) {v : V}
    (hv : v ∈ s) [Fintype (G.neighborSet v)] : #s - 1 ≤ G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem hv]
  exact Finset.card_le_card fun w hw ↦ (G.mem_neighborFinset v w).2
    (hs hv (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm)

/-- A graph without `n`-cliques has clique number less than `n`. -/
theorem CliqueFree.cliqueNum_lt {n : ℕ} (h : G.CliqueFree n) : G.cliqueNum < n := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact not_le.1 fun hn ↦ h.mono hn s hs

/-- The range of an injective family of vertices is a clique exactly when the members of the
family are pairwise adjacent. -/
theorem isClique_range_iff_pairwise {ι : Type*} {f : ι → V} (hf : Function.Injective f) :
    G.IsClique (Set.range f) ↔ Pairwise fun i j ↦ G.Adj (f i) (f j) := by
  rw [← Set.image_univ, isClique_iff, hf.injOn.pairwise_image, Set.pairwise_univ]

/-- Summing a constant over the `k`-sets of vertices that are cliques counts the `k`-cliques. -/
theorem sum_powersetCard_ite_isClique [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {M : Type*} [AddCommMonoid M] (k : ℕ) (c : M) :
    ∑ s ∈ (Finset.univ : Finset V).powersetCard k, (if G.IsClique (s : Set V) then c else 0) =
      #(G.cliqueFinset k) • c := by
  rw [← Finset.sum_filter, Finset.sum_const]
  congr 2
  ext s
  simp [mem_cliqueFinset_iff, isNClique_iff, and_comm]

/-- A finite graph has as many `2`-cliques as edges: an edge `s(a, b)` corresponds to the
`2`-clique `{a, b}`. -/
theorem card_cliqueFinset_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    #(G.cliqueFinset 2) = #G.edgeFinset := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.toFinset) (fun e he ↦ ?_)
    (fun e₁ _ e₂ _ h ↦ Sym2.ext fun a ↦ by rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset])
    (fun s hs ↦ ?_)
  · induction e using Sym2.ind with | mk x y =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rw [Sym2.toFinset_mk_eq, mem_cliqueFinset_iff, isNClique_iff, Finset.coe_pair, isClique_pair,
      Finset.card_pair he.ne]
    exact ⟨fun _ ↦ he, rfl⟩
  · rw [mem_cliqueFinset_iff, isNClique_iff] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs.2
    rw [Finset.coe_pair, isClique_pair] at hs
    exact ⟨s(a, b), by simpa using hs.1 hab, Sym2.toFinset_mk_eq⟩


/-- A clique of `G ⊔ edge u v`, for distinct vertices `u` and `v` that are not adjacent in `G`,
is not a clique of `G` exactly when it contains both `u` and `v`. -/
theorem IsClique.not_isClique_iff_of_sup_edge {u v : V} (hs : (G ⊔ edge u v).IsClique s)
    (hne : u ≠ v) (huv : ¬G.Adj u v) : ¬G.IsClique s ↔ u ∈ s ∧ v ∈ s := by
  refine ⟨fun h ↦ ⟨by_contra fun hu ↦ h ?_, by_contra fun hv ↦ h ?_⟩,
    fun ⟨hu, hv⟩ h ↦ huv (h hu hv hne)⟩
  · simpa [Set.sdiff_singleton_eq_self hu] using hs.sdiff_of_sup_edge
  · rw [edge_comm] at hs
    simpa [Set.sdiff_singleton_eq_self hv] using hs.sdiff_of_sup_edge

/-- Let `u` and `v` be distinct vertices that are not adjacent in `G`, and let `K` be a clique of
`G ⊔ edge u v` that contains every clique of `G ⊔ edge u v` through `u` and `v`. Then `K` is the
only maximal clique of `G ⊔ edge u v` that is not a clique of `G`. -/
theorem maximal_isClique_sup_edge_and_not_isClique_iff {u v : V} {K : Set V} (hne : u ≠ v)
    (huv : ¬G.Adj u v) (hK : (G ⊔ edge u v).IsClique K)
    (hmax : ∀ t, (G ⊔ edge u v).IsClique t → u ∈ t → v ∈ t → t ⊆ K) :
    Maximal (G ⊔ edge u v).IsClique s ∧ ¬G.IsClique s ↔ s = K := by
  -- the pair `{u, v}` is a clique of `G ⊔ edge u v`, so it lies in `K`
  have huvK : {u, v} ⊆ K :=
    hmax {u, v} (isClique_pair.2 fun _ ↦ by simp [sup_adj, edge_adj, hne]) (by simp) (by simp)
  have hu : u ∈ K := huvK (by simp)
  have hv : v ∈ K := huvK (by simp)
  constructor
  · rintro ⟨hs, hsG⟩
    obtain ⟨hus, hvs⟩ := (hs.1.not_isClique_iff_of_sup_edge hne huv).1 hsG
    exact hs.eq_of_subset hK (hmax s hs.1 hus hvs)
  · rintro rfl
    exact ⟨⟨hK, fun t ht hst ↦ hmax t ht (hst hu) (hst hv)⟩,
      (hK.not_isClique_iff_of_sup_edge hne huv).2 ⟨hu, hv⟩⟩

end SimpleGraph
