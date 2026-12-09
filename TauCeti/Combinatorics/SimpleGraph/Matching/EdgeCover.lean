/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

import TauCeti.Combinatorics.SimpleGraph.Matching.Konig

/-!
# Edge covers and Gallai's identity `ν + ρ = n`

An *edge cover* of a simple graph `G` is a set of edges of `G` such that every vertex lies on one
of them. This file defines edge covers and the edge cover number `ρ(G)`, and proves Gallai's
identity relating it to the matching number `ν(G) = G.matchingNum`: if every vertex of `G` has a
neighbour, then `ν(G) + ρ(G) = n`, where `n = ENat.card V`. Together with Kőnig's theorem
`ν = τ` for finite bipartite graphs and Gallai's identity `α + τ = n` for the independence and
vertex cover numbers, it gives Kőnig's edge cover theorem `α = ρ` for finite bipartite graphs
without isolated vertices.

Like `SimpleGraph.vertexCoverNum` and `SimpleGraph.matchingNum`, the edge cover number is valued
in `ℕ∞`. It is the infimum of the sizes of the edge covers, so it is `⊤` when `G` has an isolated
vertex (there is no edge cover) and when `V` is infinite (every edge cover is infinite).

The two inequalities of Gallai's identity come from two constructions, neither of which needs
`V` to be finite.

* A matching `M` extends to an edge cover by adding, at each vertex it leaves unmatched, one edge of
  `G` at that vertex; this cover has at most `|M| + |V \ V(M)|` edges, and for a maximum matching
  that number is `n − ν(G)`.
* Every finite set `F` of edges of `G` contains a matching `M` with
  `|V(F)| ≤ |M| + |F|`, where `V(F)` is the set of vertices lying on an edge of `F`. Adding the
  edges of `F` one at a time, an edge with both ends new to `V(F)` extends the matching, and any
  other edge adds at most one vertex to `V(F)`. For an edge cover `V(F)` is all of `V`.

## Main definitions

* `SimpleGraph.IsEdgeCover G F`: the set `F : Set (Sym2 V)` consists of edges of `G` and meets
  every vertex.
* `SimpleGraph.edgeCoverNum G`: the edge cover number, the infimum in `ℕ∞` of `F.encard` over edge
  covers `F` of `G`.

## Main results

* `SimpleGraph.exists_isMatching_subset_encard_le`: a set of edges contains a matching that is
  large compared to the number of vertices it meets.
* `SimpleGraph.edgeCoverNum_eq_top_iff`: the edge cover number is `⊤` exactly when `G` has an
  isolated vertex or `V` is infinite.
* `SimpleGraph.matchingNum_add_edgeCoverNum`: **Gallai's identity** `ν(G) + ρ(G) = n` for a graph
  in which every vertex has a neighbour.
* `SimpleGraph.IsBipartite.indepNum_eq_edgeCoverNum`: **Kőnig's edge cover theorem** `α(G) = ρ(G)`
  for a finite bipartite graph in which every vertex has a neighbour.

## References

* T. Gallai, *Über extreme Punkt- und Kantenmengen*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math.
  2 (1959), 133–138.
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017: §3.1, (2) and Theorem 3.1, pp. 39–40 (Gallai's identities), and Corollary 3.3a,
  p. 42 (Kőnig's edge cover theorem).
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G G' : SimpleGraph V}

/-! ### Edge covers -/

/-- A set `F` of unordered pairs is an *edge cover* of `G` if every element of `F` is an edge of
`G` and every vertex of `G` lies on some element of `F`. -/
def IsEdgeCover (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ v, ∃ e ∈ F, v ∈ e

/-- Unfolding lemma for `SimpleGraph.IsEdgeCover`. -/
theorem isEdgeCover_def {F : Set (Sym2 V)} :
    G.IsEdgeCover F ↔ F ⊆ G.edgeSet ∧ ∀ v, ∃ e ∈ F, v ∈ e :=
  Iff.rfl

/-- Every element of an edge cover is an edge. -/
theorem IsEdgeCover.subset_edgeSet {F : Set (Sym2 V)} (hF : G.IsEdgeCover F) : F ⊆ G.edgeSet :=
  hF.1

/-- Every vertex lies on an element of an edge cover. -/
theorem IsEdgeCover.exists_mem {F : Set (Sym2 V)} (hF : G.IsEdgeCover F) (v : V) :
    ∃ e ∈ F, v ∈ e :=
  hF.2 v

/-- An edge cover of `G` is an edge cover of every graph containing `G`. -/
theorem IsEdgeCover.mono {F : Set (Sym2 V)} (hF : G.IsEdgeCover F) (h : G ≤ G') :
    G'.IsEdgeCover F :=
  ⟨hF.1.trans (edgeSet_mono h), hF.2⟩

/-- The edge set of `G` is an edge cover exactly when every vertex has a neighbour. -/
theorem isEdgeCover_edgeSet_iff : G.IsEdgeCover G.edgeSet ↔ ∀ v, ∃ w, G.Adj v w := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨subset_rfl, fun v ↦ ?_⟩⟩
  · obtain ⟨e, he, hv⟩ := h.2 v
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact ⟨b, he⟩
      · exact ⟨a, (mem_edgeSet G).1 he |>.symm⟩
  · obtain ⟨w, hw⟩ := h v
    exact ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩

/-- A graph has an edge cover exactly when every vertex has a neighbour. -/
theorem exists_isEdgeCover_iff : (∃ F, G.IsEdgeCover F) ↔ ∀ v, ∃ w, G.Adj v w :=
  ⟨fun ⟨_, hF⟩ ↦ isEdgeCover_edgeSet_iff.1 ⟨subset_rfl,
    fun v ↦ (hF.2 v).imp fun _ he ↦ ⟨hF.1 he.1, he.2⟩⟩, fun h ↦ ⟨_, isEdgeCover_edgeSet_iff.2 h⟩⟩

/-! ### Matchings inside a set of edges -/

/-- Every set `F` of edges of `G` contains a matching `M` such that the set of vertices lying on an
edge of `F` has at most `|M| + |F|` elements. -/
theorem exists_isMatching_subset_encard_le {F : Set (Sym2 V)} (hFG : F ⊆ G.edgeSet) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet ⊆ F ∧
      {v | ∃ e ∈ F, v ∈ e}.encard ≤ M.edgeSet.encard + F.encard := by
  obtain hF | hF := F.finite_or_infinite
  swap
  · -- An infinite `F` has `F.encard = ⊤`, so the empty matching works.
    exact ⟨⊥, Subgraph.isMatching_bot, by simp, by simp [hF.encard_eq]⟩
  induction F, hF using Set.Finite.induction_on_subset with
  | empty => exact ⟨⊥, Subgraph.isMatching_bot, by simp, by simp⟩
  | @insert e t _ _ het ih =>
    obtain ⟨M, hM, hMt, hcard⟩ := ih ((subset_insert _ _).trans hFG)
    have hverts : M.verts ⊆ {v | ∃ e ∈ t, v ∈ e} := fun v hv ↦ by
      obtain ⟨w, hvw, -⟩ := hM hv
      exact ⟨s(v, w), hMt hvw, Sym2.mem_mk_left v w⟩
    induction e using Sym2.ind with
    | _ a b =>
    have hab : G.Adj a b := hFG (mem_insert _ _)
    have hcov : {v | ∃ e ∈ insert s(a, b) t, v ∈ e} = insert a (insert b {v | ∃ e ∈ t, v ∈ e}) := by
      ext v
      simp only [mem_insert_iff, exists_eq_or_imp, Sym2.mem_iff, mem_ofPred_eq]
      tauto
    rw [hcov, encard_insert_of_notMem het]
    by_cases hnew : a ∉ {v | ∃ e ∈ t, v ∈ e} ∧ b ∉ {v | ∃ e ∈ t, v ∈ e}
    · -- Both ends are new: the edge `ab` extends the matching.
      have hMab : s(a, b) ∉ M.edgeSet := fun h ↦ het (hMt h)
      refine ⟨M ⊔ G.subgraphOfAdj hab,
        hM.sup_subgraphOfAdj hab fun v hv ↦ ?_, ?_, ?_⟩
      · rintro (rfl | rfl)
        exacts [hnew.1 (hverts hv), hnew.2 (hverts hv)]
      · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, union_singleton]
        exact insert_subset_insert hMt
      · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, union_singleton,
          encard_insert_of_notMem hMab]
        calc (insert a (insert b {v | ∃ e ∈ t, v ∈ e})).encard
            ≤ {v | ∃ e ∈ t, v ∈ e}.encard + 1 + 1 :=
              (encard_insert_le _ _).trans (by gcongr; exact encard_insert_le _ _)
          _ ≤ M.edgeSet.encard + t.encard + 1 + 1 := by gcongr
          _ = M.edgeSet.encard + 1 + (t.encard + 1) := by ac_rfl
    · -- One end is already covered: the edge `ab` adds at most one covered vertex.
      refine ⟨M, hM, hMt.trans (subset_insert _ _), ?_⟩
      have hle : (insert a (insert b {v | ∃ e ∈ t, v ∈ e})).encard ≤
          {v | ∃ e ∈ t, v ∈ e}.encard + 1 := by
        rw [not_and_or, not_not, not_not] at hnew
        rcases hnew with ha | hb
        · rw [insert_eq_of_mem (mem_insert_of_mem _ ha)]
          exact encard_insert_le _ _
        · rw [insert_eq_of_mem hb]
          exact encard_insert_le _ _
      calc _ ≤ {v | ∃ e ∈ t, v ∈ e}.encard + 1 := hle
        _ ≤ M.edgeSet.encard + t.encard + 1 := by gcongr
        _ = M.edgeSet.encard + (t.encard + 1) := add_assoc _ _ _

/-- Every edge cover `F` of `G` contains a matching `M` such that the number of vertices is at most
`|M| + |F|`. -/
theorem IsEdgeCover.exists_isMatching_subset_card_le {F : Set (Sym2 V)} (hF : G.IsEdgeCover F) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet ⊆ F ∧
      ENat.card V ≤ M.edgeSet.encard + F.encard := by
  obtain ⟨M, hM, hMF, hcard⟩ := exists_isMatching_subset_encard_le hF.1
  rw [eq_univ_of_forall (s := {v | ∃ e ∈ F, v ∈ e}) hF.2, encard_univ] at hcard
  exact ⟨M, hM, hMF, hcard⟩

/-- For every edge cover `F` of `G`, the number of vertices is at most `ν(G) + |F|`. -/
theorem IsEdgeCover.card_le_matchingNum_add_encard {F : Set (Sym2 V)} (hF : G.IsEdgeCover F) :
    ENat.card V ≤ G.matchingNum + F.encard := by
  obtain ⟨M, hM, -, hcard⟩ := hF.exists_isMatching_subset_card_le
  exact hcard.trans (by gcongr; exact hM.encard_edgeSet_le_matchingNum)

/-- An edge cover of `G` has at least half as many elements as there are vertices. -/
theorem IsEdgeCover.card_le_two_mul_encard {F : Set (Sym2 V)} (hF : G.IsEdgeCover F) :
    ENat.card V ≤ 2 * F.encard := by
  obtain ⟨M, -, hMF, hcard⟩ := hF.exists_isMatching_subset_card_le
  exact hcard.trans (by rw [two_mul]; gcongr)

/-! ### The edge cover number -/

/-- The *edge cover number* `ρ(G)` of `G` is the infimum in `ℕ∞` of the sizes of the edge covers of
`G`. It is `⊤` when `G` has no edge cover, that is, when some vertex has no neighbour. -/
noncomputable def edgeCoverNum (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (F : Set (Sym2 V)) (_ : G.IsEdgeCover F), F.encard

/-- Unfolding lemma for `SimpleGraph.edgeCoverNum`. -/
theorem edgeCoverNum_def (G : SimpleGraph V) :
    G.edgeCoverNum = ⨅ (F : Set (Sym2 V)) (_ : G.IsEdgeCover F), F.encard :=
  (rfl)

/-- `n ≤ G.edgeCoverNum` if and only if every edge cover of `G` has at least `n` elements. -/
theorem le_edgeCoverNum_iff {n : ℕ∞} :
    n ≤ G.edgeCoverNum ↔ ∀ F, G.IsEdgeCover F → n ≤ F.encard := by
  simp [edgeCoverNum_def]

/-- The edge cover number is at most the size of any edge cover. -/
theorem IsEdgeCover.edgeCoverNum_le {F : Set (Sym2 V)} (hF : G.IsEdgeCover F) :
    G.edgeCoverNum ≤ F.encard :=
  iInf₂_le F hF

/-- If every vertex of `G` has a neighbour, some edge cover attains `G.edgeCoverNum`. -/
theorem edgeCoverNum_exists (h : ∀ v, ∃ w, G.Adj v w) :
    ∃ F, G.IsEdgeCover F ∧ F.encard = G.edgeCoverNum := by
  have : Nonempty {F : Set (Sym2 V) // G.IsEdgeCover F} := ⟨⟨_, isEdgeCover_edgeSet_iff.2 h⟩⟩
  obtain ⟨F, hF⟩ := ENat.exists_eq_iInf (fun F : {F : Set (Sym2 V) // G.IsEdgeCover F} ↦
    F.val.encard)
  exact ⟨F.val, F.property, hF.trans iInf_subtype⟩

/-- A graph with a vertex that has no neighbour has edge cover number `⊤`. -/
theorem edgeCoverNum_eq_top_of_forall_not_adj {v : V} (hv : ∀ w, ¬G.Adj v w) :
    G.edgeCoverNum = ⊤ :=
  top_le_iff.1 <| le_edgeCoverNum_iff.2 fun _ hF ↦
    (exists_isEdgeCover_iff.1 ⟨_, hF⟩ v).elim fun w hw ↦ (hv w hw).elim

/-- The number of vertices is at most twice the edge cover number. -/
theorem card_le_two_mul_edgeCoverNum (G : SimpleGraph V) :
    ENat.card V ≤ 2 * G.edgeCoverNum := by
  by_cases h : ∃ F, G.IsEdgeCover F
  · obtain ⟨F, hF, hFnum⟩ := edgeCoverNum_exists (exists_isEdgeCover_iff.1 h)
    exact hFnum ▸ hF.card_le_two_mul_encard
  · rw [edgeCoverNum_def, iInf₂_eq_top.2 fun F hF ↦ (h ⟨F, hF⟩).elim]
    exact le_top.trans_eq (ENat.mul_top two_ne_zero).symm

/-- A graph on an infinite vertex type has edge cover number `⊤`. -/
@[simp]
theorem edgeCoverNum_eq_top_of_infinite [Infinite V] (G : SimpleGraph V) :
    G.edgeCoverNum = ⊤ := by
  have h := G.card_le_two_mul_edgeCoverNum
  rw [ENat.card_eq_top_of_infinite, top_le_iff] at h
  by_contra hne
  lift G.edgeCoverNum to ℕ using hne with n
  exact ENat.natCast_ne_top (2 * n) (by exact_mod_cast h)

/-- The edge cover number of `G` is `⊤` exactly when some vertex of `G` has no neighbour or the
vertex type is infinite. -/
theorem edgeCoverNum_eq_top_iff :
    G.edgeCoverNum = ⊤ ↔ (∃ v, ∀ w, ¬G.Adj v w) ∨ Infinite V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hfin
    obtain ⟨hadj, hV⟩ := hfin
    have hle := (isEdgeCover_edgeSet_iff.2 hadj).edgeCoverNum_le
    rw [h, top_le_iff, encard_eq_top_iff] at hle
    exact hle (toFinite _)
  · rintro (⟨v, hv⟩ | hV)
    · exact edgeCoverNum_eq_top_of_forall_not_adj hv
    · exact G.edgeCoverNum_eq_top_of_infinite

/-- The graph on the empty vertex type has edge cover number `0`. -/
@[simp]
theorem edgeCoverNum_of_isEmpty [IsEmpty V] : G.edgeCoverNum = 0 :=
  nonpos_iff_eq_zero.1 <| (IsEdgeCover.edgeCoverNum_le (F := ∅)
    ⟨empty_subset _, fun v ↦ isEmptyElim v⟩).trans_eq encard_empty

/-- The edge cover number of `G` is `0` exactly when the vertex type is empty. -/
@[simp]
theorem edgeCoverNum_eq_zero : G.edgeCoverNum = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ edgeCoverNum_of_isEmpty⟩
  have hcard := G.card_le_two_mul_edgeCoverNum
  rw [h, mul_zero, nonpos_iff_eq_zero, ENat.card_eq_zero_iff_empty] at hcard
  exact hcard

/-- Adding edges does not increase the edge cover number. -/
@[gcongr]
theorem edgeCoverNum_anti (h : G ≤ G') : G'.edgeCoverNum ≤ G.edgeCoverNum :=
  le_edgeCoverNum_iff.2 fun _ hF ↦ (hF.mono h).edgeCoverNum_le

/-! ### Gallai's identity -/

/-- If every vertex of `G` has a neighbour, a matching `M` extends to an edge cover with at most
`|M| + |V \ V(M)|` edges, so `ρ(G) ≤ |M| + |V \ V(M)|`. -/
theorem Subgraph.IsMatching.edgeCoverNum_le_encard_edgeSet_add_encard_compl {M : G.Subgraph}
    (hM : M.IsMatching) (h : ∀ v, ∃ w, G.Adj v w) :
    G.edgeCoverNum ≤ M.edgeSet.encard + M.vertsᶜ.encard := by
  choose f hf using h
  have hcover : G.IsEdgeCover (M.edgeSet ∪ (fun v ↦ s(v, f v)) '' M.vertsᶜ) := by
    refine ⟨union_subset M.edgeSet_subset ?_, fun v ↦ ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact hf v
    · by_cases hv : v ∈ M.verts
      · obtain ⟨w, hvw, -⟩ := hM hv
        exact ⟨s(v, w), Or.inl hvw, Sym2.mem_mk_left v w⟩
      · exact ⟨s(v, f v), Or.inr ⟨v, hv, rfl⟩, Sym2.mem_mk_left v (f v)⟩
  exact hcover.edgeCoverNum_le.trans <|
    (encard_union_le _ _).trans (by gcongr; exact encard_image_le _ _)

/-- **Gallai's identity.** If every vertex of `G` has a neighbour, then the matching number and
the edge cover number of `G` add up to the number of vertices: `ν(G) + ρ(G) = n`. On an infinite
vertex type both sides are `⊤`. -/
theorem matchingNum_add_edgeCoverNum (h : ∀ v, ∃ w, G.Adj v w) :
    G.matchingNum + G.edgeCoverNum = ENat.card V := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne G.matchingNum ⊤ with htop | hfin
    · have hcard := G.matchingNum_le_card
      rw [htop, top_le_iff] at hcard
      exact hcard ▸ le_top
    · obtain ⟨M, hM, hMnum⟩ := G.matchingNum_exists hfin
      calc G.matchingNum + G.edgeCoverNum
          ≤ M.edgeSet.encard + (M.edgeSet.encard + M.vertsᶜ.encard) := by
            rw [← hMnum]
            gcongr
            exact hM.edgeCoverNum_le_encard_edgeSet_add_encard_compl h
        _ = M.verts.encard + M.vertsᶜ.encard := by rw [hM.encard_verts, two_mul, add_assoc]
        _ = ENat.card V := encard_add_encard_compl _
  · obtain ⟨F, hF, hFnum⟩ := edgeCoverNum_exists h
    exact hFnum ▸ hF.card_le_matchingNum_add_encard

/-- **Kőnig's edge cover theorem.** In a finite bipartite graph in which every vertex has a
neighbour, the independence number equals the edge cover number: `α(G) = ρ(G)`. -/
theorem IsBipartite.indepNum_eq_edgeCoverNum [Finite V] (hG : G.IsBipartite)
    (h : ∀ v, ∃ w, G.Adj v w) : (G.indepNum : ℕ∞) = G.edgeCoverNum := by
  have hsum : (G.indepNum : ℕ∞) + G.vertexCoverNum = G.edgeCoverNum + G.vertexCoverNum := by
    rw [indepNum_add_vertexCoverNum_eq_enatCard, ← hG.matchingNum_eq_vertexCoverNum, add_comm,
      matchingNum_add_edgeCoverNum h]
  exact (ENat.add_left_injective_of_ne_top vertexCoverNum_ne_top_of_finite) hsum

end SimpleGraph
