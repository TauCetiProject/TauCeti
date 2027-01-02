/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Logic.Equiv.Bool
public import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.Data.Fin.Parity

/-!
# Bipartite restrictions and two-colourings

Restricting a graph to pairs between two sets is intersection with the corresponding
restriction of the complete graph (`SimpleGraph.between_eq_inf_top_between`), and on a finite
vertex type the same decomposition holds for `edgeFinset` (`SimpleGraph.edgeFinset_between`),
with `(⊤ : SimpleGraph V).between S T` having `S.toFinset.card * T.toFinset.card` edges when `S`
and `T` are disjoint (`SimpleGraph.card_edgeFinset_top_between`). Complete-graph cuts characterize
adjacency unconditionally via `Xor` (`SimpleGraph.top_between_compl_adj` and
`SimpleGraph.symmDiff_top_between_compl_adj`) and respect symmetric difference
(`SimpleGraph.top_between_symmDiff`). A bipartition `G.IsBipartiteWith s t`
extends to a covering bipartition on the whole vertex type by adjoining the remaining isolated
vertices to either side (`SimpleGraph.IsBipartiteWith.compl_right` and
`SimpleGraph.IsBipartiteWith.compl_left`), and yields vertex covers given by either side or by
replacing any subset `S` of the left side with its neighbours
(`SimpleGraph.IsBipartiteWith.isVertexCover_left`,
`SimpleGraph.IsBipartiteWith.isVertexCover_right`, and
`SimpleGraph.IsBipartiteWith.isVertexCover_sdiff_union_biUnion_neighborSet`).

A walk in a graph coloured by `Bool` has even length exactly when its endpoints have the same
colour (`SimpleGraph.Coloring.even_length_iff_congr`). On a preconnected graph every two vertices
are joined by a walk, so whether two vertices share a colour does not depend on the colouring.
Hence a preconnected graph carries at most two colourings by `Bool`, and any two of them either
agree or are exchanged by `not`. In particular the two colour classes of a connected bipartite
graph are determined up to their order, which is what makes constructions from a bipartition of a
tree, such as the bipartite Coxeter element of a Coxeter system with a tree as Coxeter graph,
independent of the colouring up to exchanging the two classes.

Likewise an endomorphism of a preconnected graph either keeps the colour of every vertex or changes
the colour of every vertex; a permutation doing the latter matches the two colour classes, so the
graph has an even number of vertices (`TauCeti.two_mul_card_filter_eq_true`). A cycle graph has a
two-colouring exactly when it has an even number of vertices or a single vertex; on a cycle, which
of the two happens is read off the parity of the number of steps the endomorphism moves a single
vertex. Deleting any vertex of a cycle graph leaves a graph with a two-colouring.

Deleting one part of a bipartite graph isolates every vertex of the other part, so it leaves at
least as many connected components as the other part has vertices; this is how an unbalanced
bipartition violates the toughness bounds for Hamiltonian cycles and paths. In the complete
bipartite graph the independent sets are exactly the sets lying in one side, so on finite sides its
independence number is the size of the larger side.

A `k`-regular bipartite graph on `2k` vertices is the complete bipartite graph `K_{k,k}`: counting
edges from either side shows that both colour classes have `k` vertices, so each vertex is
adjacent to the whole of the other class.

A graph is bipartite exactly when it has no cycle of odd length. A non-bipartite graph has a
closed walk of odd length, and a shortest one is a cycle: a repeated vertex would split it into
two shorter closed walks, one of them of odd length.

## Main results

* `SimpleGraph.top_between_compl_adj`, `SimpleGraph.symmDiff_top_between_compl_adj`: adjacency in
  `(⊤ : SimpleGraph V).between S Sᶜ` and in `G ∆ (⊤ : SimpleGraph V).between S Sᶜ` is given by
  `Xor`.
* `SimpleGraph.edgeFinset_between`, `SimpleGraph.card_edgeFinset_top_between`: edge finset of
  `G.between S T` and edge count of `(⊤ : SimpleGraph V).between S T` for disjoint `S` and `T`;
  `SimpleGraph.edgeSet_top_between` and `SimpleGraph.ncard_edgeSet_top_between` give the edges of
  the latter, and their number, on any vertex type.
* `SimpleGraph.card_edgeFinset_between`: the edges between disjoint finite sets `s` and `t` are
  counted by the degrees from `s` into `t`; `SimpleGraph.card_edgeFinset_between_compl` is the
  case of the cut of `s`.
* `SimpleGraph.IsBipartiteWith.compl_right`, `SimpleGraph.IsBipartiteWith.compl_left`: extending a
  bipartition to cover the whole vertex type.
* `SimpleGraph.IsBipartiteWith.isVertexCover_left`,
  `SimpleGraph.IsBipartiteWith.isVertexCover_right`,
  `SimpleGraph.IsBipartiteWith.isVertexCover_sdiff_union_biUnion_neighborSet`: vertex covers
  associated with a bipartition.
* `SimpleGraph.IsBipartiteWith.pathGraph`: the even and the odd vertices form a bipartition of a
  path.
* `SimpleGraph.IsBipartiteWith.ncard_le_card_connectedComponent_induce_compl`: deleting one part of
  a bipartite graph leaves at least as many components as the other part has vertices.
* `SimpleGraph.isIndepSet_completeBipartiteGraph_iff`,
  `SimpleGraph.indepNum_completeBipartiteGraph`: the independent sets of a complete bipartite graph
  lie in one side, and its independence number is the size of the larger side.
* `SimpleGraph.exists_odd_cycleGraph_isContained_of_not_isBipartite`: a graph that is not
  bipartite contains a cycle graph of odd length at least three.
* `SimpleGraph.isBipartite_iff_forall_isCycle_even_length`: a graph is bipartite exactly when
  all its cycles have even length.
* `SimpleGraph.IsBipartite.exists_sign`: a bipartite graph carries a sign `±1` changing along
  every edge.
* `SimpleGraph.isBipartite_of_forall_adj_pos_iff_neg`: a graph carrying a nowhere-zero function
  with opposite signs at the two ends of every edge is bipartite.
* `SimpleGraph.Reachable.eq_zero_of_forall_adj_add_eq_zero`,
  `SimpleGraph.ConnectedComponent.isBipartite_induce_supp_of_forall_adj_add_eq_zero` and
  `SimpleGraph.exists_ne_zero_forall_adj_add_eq_zero_iff`: over a nontrivial linearly ordered
  additive group, a nonzero function whose values add to zero along every edge exists exactly
  when some connected component is bipartite; its sign is a proper `2`-colouring of each
  component where it does not vanish.
* `SimpleGraph.Colorable.dist_ne_of_adj`: in a `2`-colourable graph, adjacent vertices lie at
  different distances from every vertex of their component, and
  `SimpleGraph.Colorable.dist_eq_dist_add_one_of_adj_of_reachable`: these distances differ by
  exactly `1`.
* `SimpleGraph.Coloring.eq_not_of_adj`: in a graph coloured by `Bool`, adjacent vertices have
  opposite colours. Hence `SimpleGraph.Coloring.natCard_adj_eq_degree` and
  `SimpleGraph.Coloring.natCard_adj_adj_eq_ncard_commonNeighbors`: counting the neighbours of a
  vertex, or its common neighbours with another vertex, within the opposite colour class counts
  all of them.
* `SimpleGraph.Coloring.eq_or_eq_recolorOfEquiv_boolNot`: on a preconnected graph, two
  `Bool`-colourings agree or differ by exchanging the colours.
* `SimpleGraph.Coloring.agreementEquiv`: the `Bool`-colourings of a graph with a `Bool`-colouring
  `c₀` correspond to the sets of vertices that no edge leaves, through the set where a colouring
  agrees with `c₀`.
* `SimpleGraph.Coloring.forall_apply_eq_or_forall_apply_eq_not`: on a preconnected graph, an
  endomorphism either keeps the colour of every vertex or changes the colour of every vertex.
* `SimpleGraph.IsRegularOfDegree.nonempty_iso_completeBipartiteGraph`: a `k`-regular bipartite
  graph on `2k` vertices is isomorphic to the complete bipartite graph `K_{k,k}`, which is
  `k`-regular (`SimpleGraph.isRegularOfDegree_completeBipartiteGraph`). When both sides are
  nonempty, `K_{a,b}` has maximum degree `max a b` (`SimpleGraph.maxDegree_completeBipartiteGraph`).
* `SimpleGraph.connected_completeBipartiteGraph`: `K_{a,b}` is connected for `a, b ≥ 1`.
* `SimpleGraph.isBipartite_cycleGraph_iff`: a cycle graph is bipartite exactly when it has an even
  number of vertices or a single vertex.
* `SimpleGraph.colorable_induce_compl_singleton_cycleGraph`: deleting a vertex from a cycle graph
  leaves a bipartite graph.
* `SimpleGraph.Coloring.cycleGraph_apply_add_eq_iff_even_val`,
  `SimpleGraph.Coloring.cycleGraph_forall_apply_eq_iff_even_val_apply_zero` and
  `SimpleGraph.Coloring.cycleGraph_forall_apply_eq_not_iff_odd_val_apply_zero`: colours alternate
  around a cycle, so an endomorphism of a cycle preserves the colours exactly when it moves `0` an
  even number of steps, and exchanges them exactly when it moves `0` an odd number of steps.

The results on functions adding to zero along every edge are adapted from
`ASGT/GraphSpectra/SpectralTheory.lean` (`eq_zero_of_reachable_of_forall_adj_add_eq_zero` and
`ConnectedComponent.isBipartite_of_exists_ne_zero_of_forall_adj_add_eq_zero`) of the project
`lean-ASGT` (https://github.com/bjbraams/lean-ASGT).
-/

public section

open scoped symmDiff Finset

namespace SimpleGraph

variable {V : Type*}

/-- Restricting a graph to pairs between two sets is intersection with the corresponding
restriction of the complete graph. -/
theorem between_eq_inf_top_between (G : SimpleGraph V) (s t : Set V) :
    G.between s t = G ⊓ (⊤ : SimpleGraph V).between s t := by
  ext u v
  simp only [between_adj, inf_adj, top_adj]
  exact and_congr_right fun h ↦ (and_iff_right h.ne).symm

/-- Two vertices are adjacent in the complete-graph cut `(⊤ : SimpleGraph V).between S Sᶜ` if and
only if exactly one of them belongs to `S`. -/
@[simp]
theorem top_between_compl_adj (S : Set V) {u v : V} :
    ((⊤ : SimpleGraph V).between S Sᶜ).Adj u v ↔ Xor (u ∈ S) (v ∈ S) := by
  rw [between_adj, top_adj, Set.mem_compl_iff, Set.mem_compl_iff, Xor]
  refine ⟨?_, fun h => ⟨by rintro rfl; tauto, ?_⟩⟩ <;> tauto

/-- Adjacency in `G` after toggling the cut `(⊤ : SimpleGraph V).between S Sᶜ` is given by `Xor`.
-/
theorem symmDiff_top_between_compl_adj (G : SimpleGraph V) (S : Set V) {u v : V} :
    (G ∆ (⊤ : SimpleGraph V).between S Sᶜ).Adj u v ↔
      Xor (G.Adj u v) (Xor (u ∈ S) (v ∈ S)) := by
  rw [symmDiff_adj, top_between_compl_adj]

/-- The complete-graph cut of `S ∆ T` is the symmetric difference of the cuts of `S` and `T`. -/
theorem top_between_symmDiff (S T : Set V) :
    (⊤ : SimpleGraph V).between (S ∆ T) (S ∆ T)ᶜ =
      (⊤ : SimpleGraph V).between S Sᶜ ∆ (⊤ : SimpleGraph V).between T Tᶜ := by
  ext u v
  simp only [between_adj, top_adj, Set.mem_compl_iff, symmDiff_def, Set.mem_union,
    Set.mem_sdiff, sup_adj, sdiff_adj]
  tauto

/-- For disjoint vertex sets `S` and `T`, the edges of the complete graph between `S` and `T` are
the unordered pairs of a vertex of `S` and a vertex of `T`. -/
theorem edgeSet_top_between {S T : Set V} (hST : Disjoint S T) :
    ((⊤ : SimpleGraph V).between S T).edgeSet = (fun p : V × V ↦ s(p.1, p.2)) '' S ×ˢ T := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    have huv (hu : u ∈ S) (hv : v ∈ T) : u ≠ v := hST.ne_of_mem hu hv
    have hvu (hu : u ∈ T) (hv : v ∈ S) : u ≠ v := (hST.ne_of_mem hv hu).symm
    simp only [mem_edgeSet, between_adj, top_adj, Set.mem_image, Set.mem_prod, Prod.exists,
      Sym2.eq_iff]
    grind

/-- For disjoint vertex sets `S` and `T`, the complete-graph restriction between `S` and `T` has
`S.ncard * T.ncard` edges. When one of the sets is infinite, both sides are `0`. -/
theorem ncard_edgeSet_top_between {S T : Set V} (hST : Disjoint S T) :
    ((⊤ : SimpleGraph V).between S T).edgeSet.ncard = S.ncard * T.ncard := by
  rw [edgeSet_top_between hST, Set.InjOn.ncard_image, Set.ncard_prod]
  rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ h
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (Set.disjoint_left.mp hST hp₁.1 hp₂.2).elim

section Finite

variable [Fintype V] [DecidableEq V]

/-- The edge finset of `G.between S T` is the intersection of `G.edgeFinset` with the edges of the
complete graph between `S` and `T`. -/
theorem edgeFinset_between (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Set V)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] :
    (G.between S T).edgeFinset = G.edgeFinset ∩ ((⊤ : SimpleGraph V).between S T).edgeFinset := by
  rw [edgeFinset_inj.mpr (between_eq_inf_top_between G S T), edgeFinset_inf]

/-- For disjoint vertex sets `S` and `T`, the complete-graph restriction between `S` and `T` has
`S.toFinset.card * T.toFinset.card` edges. -/
theorem card_edgeFinset_top_between {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
    (hST : Disjoint S T) :
    ((⊤ : SimpleGraph V).between S T).edgeFinset.card = S.toFinset.card * T.toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
    ← ncard_edgeSet_top_between hST, ← coe_edgeFinset, Set.ncard_coe_finset]

end Finite

/-- The edges of `G` between disjoint finite sets `s` and `t` are counted by the degrees from `s`
into `t`. -/
theorem card_edgeFinset_between (G : SimpleGraph V) [DecidableRel G.Adj] {s t : Finset V}
    [Fintype (G.between ↑s ↑t).edgeSet] (h : Disjoint s t) :
    #(G.between ↑s ↑t).edgeFinset = ∑ v ∈ s, #{w ∈ t | G.Adj v w} := by
  have hpairs : ∑ v ∈ s, #{w ∈ t | G.Adj v w} = #{p ∈ s ×ˢ t | G.Adj p.1 p.2} := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hpairs]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rw [mem_edgeFinset, mem_edgeSet, between_adj]
    exact ⟨hp.2, Or.inl hp.1⟩
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
    simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp'.1.2 (Finset.disjoint_left.mp h hp.1.1)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, between_adj, Finset.mem_coe] at he
      obtain ⟨hab, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := he
      · exact ⟨(a, b), by simp [ha, hb, hab], rfl⟩
      · exact ⟨(b, a), by simp [ha, hb, hab.symm], Sym2.eq_swap⟩

/-- The edges of `G` across the cut of a finite set `s` are counted by the degrees from `s` into
its complement. -/
theorem card_edgeFinset_between_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) [Fintype (G.between ↑s (↑s)ᶜ).edgeSet] :
    #(G.between ↑s (↑s)ᶜ).edgeFinset = ∑ v ∈ s, #{w ∈ sᶜ | G.Adj v w} := by
  classical
  rw [← card_edgeFinset_between G disjoint_compl_right]
  congr! 2
  rw [Finset.coe_compl]

/-- Adjoining all vertices outside `s ∪ t` to the right side yields a bipartition with sides `s`
and `sᶜ` covering the whole vertex type. -/
theorem IsBipartiteWith.compl_right {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) : G.IsBipartiteWith s sᶜ where
  disjoint := disjoint_compl_right
  mem_of_adj _ _ hadj := (h.mem_of_adj hadj).imp
    (And.imp_right fun hx ↦ h.disjoint.subset_compl_left hx)
    (And.imp_left fun hx ↦ h.disjoint.subset_compl_left hx)

/-- Adjoining all vertices outside `s ∪ t` to the left side yields a bipartition with sides `tᶜ`
and `t` covering the whole vertex type. -/
theorem IsBipartiteWith.compl_left {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) : G.IsBipartiteWith tᶜ t :=
  h.symm.compl_right.symm

/-- The left side of a bipartition is a vertex cover. -/
theorem IsBipartiteWith.isVertexCover_left {G : SimpleGraph V} {L R : Set V}
    (h : G.IsBipartiteWith L R) : G.IsVertexCover L :=
  fun _ _ hadj ↦ (h.mem_of_adj hadj).imp And.left And.right

/-- The right side of a bipartition is a vertex cover. -/
theorem IsBipartiteWith.isVertexCover_right {G : SimpleGraph V} {L R : Set V}
    (h : G.IsBipartiteWith L R) : G.IsVertexCover R :=
  h.symm.isVertexCover_left

/-- The even and the odd vertices form a bipartition of the path on `n` vertices `0, …, n - 1`. -/
protected theorem IsBipartiteWith.pathGraph (n : ℕ) :
    (pathGraph n).IsBipartiteWith {i | Even (i : ℕ)} {i | Odd (i : ℕ)} where
  disjoint := Set.disjoint_left.mpr fun _ h h' ↦ Nat.not_odd_iff_even.mpr h h'
  mem_of_adj u v huv := by
    rw [pathGraph_adj] at huv
    simp only [Set.mem_ofPred_eq, Nat.even_iff, Nat.odd_iff]
    omega

/-- Removing any set `S` from the left side `L` of a bipartition and adjoining the neighbours of
`S` yields a vertex cover of `G`. -/
theorem IsBipartiteWith.isVertexCover_sdiff_union_biUnion_neighborSet {G : SimpleGraph V}
    {L R : Set V} (h : G.IsBipartiteWith L R) (S : Set V) :
    G.IsVertexCover ((L \ S) ∪ ⋃ x ∈ S, G.neighborSet x) := by
  intro u v huv
  rcases h.mem_of_adj huv with ⟨huL, -⟩ | ⟨-, hvL⟩
  · by_cases huS : u ∈ S
    · exact Or.inr (Set.subset_union_right <| Set.mem_biUnion huS huv)
    · exact Or.inl (Set.subset_union_left ⟨huL, huS⟩)
  · by_cases hvS : v ∈ S
    · exact Or.inl (Set.subset_union_right <| Set.mem_biUnion hvS huv.symm)
    · exact Or.inr (Set.subset_union_left ⟨hvL, hvS⟩)

/-- Deleting one part of a bipartite graph isolates each vertex of the other part, so it leaves
at least as many connected components as the other part has vertices. -/
theorem IsBipartiteWith.ncard_le_card_connectedComponent_induce_compl [Finite V]
    {G : SimpleGraph V} {s t : Set V} (h : G.IsBipartiteWith s t) :
    t.ncard ≤ Nat.card (G.induce sᶜ).ConnectedComponent := by
  let H := G.induce sᶜ
  let f (x : t) : H.ConnectedComponent :=
    H.connectedComponentMk ⟨x, Set.disjoint_right.mp h.disjoint x.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    obtain ⟨z, hz⟩ :=
      (ConnectedComponent.exact hxy).nonempty_neighborSet_left (by simpa using hne)
    exact z.property (h.symm.mem_of_mem_adj x.property hz)
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

/-- **A cycle graph is bipartite exactly when it has an even number of vertices**, or a single
vertex, in which case it has no edges. -/
@[simp]
theorem isBipartite_cycleGraph_iff {n : ℕ} : (cycleGraph n).IsBipartite ↔ Even n ∨ n = 1 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h3 := chromaticNumber_cycleGraph_of_odd n (by have := hn.1.pos; omega) hn.1
    exact absurd (h3.symm.trans_le h.chromaticNumber_le) (by decide)
  · rintro (h | rfl)
    · exact IsBipartite.cycleGraph_of_even h
    · exact (colorable_of_fintype _).mono (by simp)

/-- Deleting a vertex `v` from a cycle graph leaves a bipartite graph: colour each remaining vertex
`x` by the parity of the number of steps forward from `v` to `x`. -/
theorem colorable_induce_compl_singleton_cycleGraph {n : ℕ} (v : Fin n) :
    ((cycleGraph n).induce {v}ᶜ).Colorable 2 := by
  let f : ({v}ᶜ : Set (Fin n)) → Bool := fun x ↦ decide
    ((if (x : Fin n).val < v.val then (x : Fin n).val + n - v.val else (x : Fin n).val - v.val) %
      2 = 0)
  refine (Coloring.mk f fun {a b} hab ↦ ?_).colorable.mono (by simp)
  have ha : (a : Fin n) ≠ v := a.property
  have hb : (b : Fin n) ≠ v := b.property
  rcases eq_or_ne n 1 with rfl | hn
  · exact absurd (Subsingleton.elim _ _) ha
  rw [induce_adj, TauCeti.cycleGraph_adj_iff_val hn] at hab
  rw [Fin.ne_iff_vne] at ha hb
  have := (a : Fin n).isLt
  have := (b : Fin n).isLt
  simp only [f, ne_eq, decide_eq_decide]
  split_ifs <;> omega

/-- A closed sequence `f 0, f 1, …, f k = f 0` of odd length `k` whose consecutive terms are
adjacent contains a cycle graph of odd length at least three. If a vertex repeats at positions
`a < b < k`, the sequence splits into closed sequences of lengths `b - a` and `k - (b - a)`, one
of which is odd and shorter; otherwise the sequence is itself a cycle. -/
private theorem exists_odd_cycleGraph_isContained {G : SimpleGraph V} (k : ℕ) (hk : Odd k)
    (f : ℕ → V) (hf : ∀ i < k, G.Adj (f i) (f (i + 1))) (hfk : f k = f 0) :
    ∃ n, Odd n ∧ 2 < n ∧ cycleGraph n ⊑ G := by
  induction k using Nat.strong_induction_on generalizing f with
  | _ k ih =>
  by_cases hrep : ∃ a b, a < b ∧ b < k ∧ f a = f b
  · obtain ⟨a, b, hab, hbk, he⟩ := hrep
    rcases Nat.even_or_odd (b - a) with hev | hodd
    · -- skipping from position `a` to position `b` leaves a closed sequence of odd length
      refine ih (k - (b - a)) (by omega) (Nat.Odd.sub_even (by omega) hk hev)
        (fun i ↦ if i ≤ a then f i else f (i + (b - a))) (fun i hi ↦ ?_) ?_
      · split_ifs with h₁ h₂ h₂
        · exact hf i (by omega)
        · -- the step from position `a` jumps to position `b + 1`
          have hia : i = a := by omega
          have hjump : a + 1 + (b - a) = b + 1 := by omega
          rw [hia, he, hjump]
          exact hf b hbk
        · omega
        · rw [Nat.add_right_comm i 1 (b - a)]
          exact hf _ (by omega)
      · have hlast : ¬k - (b - a) ≤ a := by omega
        have hend : k - (b - a) + (b - a) = k := by omega
        simp only [hlast, Nat.zero_le, ↓reduceIte, hend, hfk]
    · -- the closed sequence from position `a` to position `b` has odd length
      refine ih (b - a) (by omega) hodd (fun i ↦ f (a + i)) (fun i hi ↦ hf (a + i) (by omega)) ?_
      have hend : a + (b - a) = b := by omega
      simp only [add_zero, hend, he]
  · push Not at hrep
    have hk₁ : k ≠ 1 := by
      rintro rfl
      exact (hf 0 one_pos).ne (by simpa using hfk.symm)
    refine ⟨k, hk, by obtain ⟨m, rfl⟩ := hk; omega,
      ⟨⟨⟨fun i ↦ f i, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩⟩
    · rcases (TauCeti.cycleGraph_adj_iff_val hk₁).1 hij with h | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h]
        exact hf i i.isLt
      · rw [h]
        exact (hf j j.isLt).symm
      · -- wraparound: `i` is the first position and `j` the last
        have := hf j (by omega)
        rw [h₂, hfk, ← h₁] at this
        exact this.symm
      · have := hf i (by omega)
        rw [h₂, hfk, ← h₁] at this
        exact this
    · by_contra hne
      rcases Fin.lt_or_lt_of_ne hne with h | h
      · exact hrep i j h j.isLt hij
      · exact hrep j i h i.isLt hij.symm

/-- **A graph that is not bipartite contains a cycle graph of odd length at least three**: a
shortest closed walk of odd length is a cycle. -/
theorem exists_odd_cycleGraph_isContained_of_not_isBipartite {G : SimpleGraph V}
    (hG : ¬G.IsBipartite) : ∃ n, Odd n ∧ 2 < n ∧ cycleGraph n ⊑ G := by
  rw [isBipartite_iff_forall_walk_even_length] at hG
  push Not at hG
  obtain ⟨v, p, hp⟩ := hG
  exact exists_odd_cycleGraph_isContained p.length hp p.getVert
    (fun i hi ↦ p.adj_getVert_succ hi) (by simp)

/-- **A graph is bipartite exactly when all its cycles have even length** (Kőnig). -/
theorem isBipartite_iff_forall_isCycle_even_length {G : SimpleGraph V} :
    G.IsBipartite ↔ ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → Even p.length := by
  refine ⟨fun h v p _ ↦ isBipartite_iff_forall_walk_even_length.1 h v p, fun h ↦ ?_⟩
  by_contra hG
  obtain ⟨n, hn, hn₂, hc⟩ := exists_odd_cycleGraph_isContained_of_not_isBipartite hG
  obtain ⟨u, q, hq, rfl⟩ := (cycleGraph_isContained_iff hn₂).1 hc
  exact Nat.not_even_iff_odd.2 hn (h q hq)

/-- **The sign of a two-colouring.** A bipartite graph carries a sign `ε v = ±1`, with values in
any type with one and an involutive negation, which changes along every edge. -/
theorem IsBipartite.exists_sign {R : Type*} [One R] [InvolutiveNeg R] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ ε : V → R, (∀ ⦃v w⦄, G.Adj v w → ε v = -ε w) ∧ ∀ v, ε v = 1 ∨ ε v = -1 := by
  obtain ⟨c⟩ := hG
  refine ⟨fun v ↦ if c v = 0 then 1 else -1, fun v w h ↦ ?_, fun v ↦ ?_⟩
  · have hc := c.valid h
    beta_reduce
    revert hc
    generalize c v = x, c w = y
    fin_cases x <;> fin_cases y <;> simp
  · beta_reduce
    split_ifs <;> simp

/-- A function whose values add to zero along every edge vanishes throughout the connected
component of each of its zeros. -/
theorem Reachable.eq_zero_of_forall_adj_add_eq_zero {R : Type*} [AddZeroClass R]
    {G : SimpleGraph V} {u : V → R} {x y : V} (h : G.Reachable x y)
    (hu : ∀ ⦃a b⦄, G.Adj a b → u a + u b = 0) (hx : u x = 0) : u y = 0 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (by simpa [hx] using hu hadj)

/-- If a nowhere-zero function with values in a linear order takes opposite signs at the two ends of
every edge, then the graph is bipartite: the sign of the function is a proper `2`-colouring. -/
theorem isBipartite_of_forall_adj_pos_iff_neg {R : Type*} [Zero R] [LinearOrder R]
    {G : SimpleGraph V} {u : V → R} (hne : ∀ v, u v ≠ 0)
    (hu : ∀ ⦃v w⦄, G.Adj v w → (0 < u v ↔ u w < 0)) : G.IsBipartite :=
  IsBipartiteWith.isBipartite (s := {v | 0 < u v}) (t := {v | u v < 0})
    ⟨Set.disjoint_left.2 fun _ h h' ↦ lt_asymm h h', fun v _ h ↦ (hne v).lt_or_gt.elim
      (fun hv ↦ .inr ⟨hv, (hu h.symm).2 hv⟩) fun hv ↦ .inl ⟨hv, (hu h).1 hv⟩⟩

/-- If a function with values in a linearly ordered additive monoid adds to zero
along every edge and does not vanish at some vertex of a connected component, then that
component is bipartite: the sign of the function is a proper `2`-colouring of it. -/
theorem ConnectedComponent.isBipartite_induce_supp_of_forall_adj_add_eq_zero {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] {G : SimpleGraph V}
    (c : G.ConnectedComponent) {u : V → R} (hu : ∀ ⦃a b⦄, G.Adj a b → u a + u b = 0) {x : V}
    (hx : x ∈ c.supp) (hux : u x ≠ 0) : (G.induce c.supp).IsBipartite := by
  have hne (y : c.supp) : u y ≠ 0 := fun hy ↦ hux <|
    (ConnectedComponent.eq.mp (y.property.trans hx.symm)).eq_zero_of_forall_adj_add_eq_zero hu hy
  refine isBipartite_of_forall_adj_pos_iff_neg hne fun a b hab ↦ ?_
  have hab' : u a + u b = 0 := hu (induce_adj.mp hab)
  -- Two values of the same strict sign cannot add to zero.
  exact ⟨fun ha ↦ (hne b).lt_or_gt.resolve_right fun hb ↦
      (hb.trans_le (le_add_of_nonneg_left ha.le)).ne' hab',
    fun hb ↦ (hne a).lt_or_gt.resolve_left fun ha ↦
      ((add_le_of_nonpos_left ha.le).trans_lt hb).ne hab'⟩

/-- **Bipartite components and sign-alternating functions.** Over a nontrivial linearly ordered
additive group, a graph carries a nonzero function whose values add to zero along every edge
exactly when some connected component of the graph is bipartite. -/
theorem exists_ne_zero_forall_adj_add_eq_zero_iff (G : SimpleGraph V) {R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] [Nontrivial R] :
    (∃ u : V → R, u ≠ 0 ∧ ∀ ⦃a b⦄, G.Adj a b → u a + u b = 0) ↔
      ∃ c : G.ConnectedComponent, (G.induce c.supp).IsBipartite := by
  refine ⟨fun ⟨u, hu0, hu⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hu0
    exact ⟨G.connectedComponentMk x,
      (G.connectedComponentMk x).isBipartite_induce_supp_of_forall_adj_add_eq_zero hu rfl hx⟩
  · obtain ⟨r, hr⟩ := exists_ne (0 : R)
    obtain ⟨ε, hε, hε1⟩ := hc.exists_sign (R := ℤ)
    obtain ⟨x, hx⟩ := c.nonempty_supp
    classical
    refine ⟨fun v ↦ if h : v ∈ c.supp then ε ⟨v, h⟩ • r else 0, Function.ne_iff.mpr ⟨x, ?_⟩,
      fun a b hab ↦ ?_⟩
    · rcases hε1 ⟨x, hx⟩ with h | h <;> simp [hx, h, hr]
    · by_cases ha : a ∈ c.supp
      · have hb : b ∈ c.supp := (c.mem_supp_congr_adj hab).mp ha
        simp only [ha, hb, dite_true, ← add_smul,
          hε (induce_adj.mpr hab : (G.induce c.supp).Adj ⟨a, ha⟩ ⟨b, hb⟩), neg_add_cancel,
          zero_smul]
      · have hb : b ∉ c.supp := fun hb ↦ ha ((c.mem_supp_congr_adj hab).mpr hb)
        simp [ha, hb]

/-! ### Regular bipartite graphs and complete bipartite graphs -/

/-- A set of vertices of a complete bipartite graph is independent exactly when it lies in one of
the two sides. -/
theorem isIndepSet_completeBipartiteGraph_iff {α β : Type*} {s : Set (α ⊕ β)} :
    (completeBipartiteGraph α β).IsIndepSet s ↔
      s ⊆ Set.range Sum.inl ∨ s ⊆ Set.range Sum.inr := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hs
    obtain ⟨⟨x, hxs, hx⟩, ⟨y, hys, hy⟩⟩ := Set.not_subset.1 hs.1, Set.not_subset.1 hs.2
    obtain ⟨b, rfl⟩ : ∃ b, x = .inr b := by cases x <;> simp_all
    obtain ⟨a, rfl⟩ : ∃ a, y = .inl a := by cases y <;> simp_all
    exact h hxs hys (by simp) (by simp)
  · rintro (hs | hs) x hx y hy - hxy <;>
      obtain ⟨a, rfl⟩ := hs hx <;> obtain ⟨b, rfl⟩ := hs hy <;> simp at hxy

section CompleteBipartite

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The independence number of a finite complete bipartite graph is the size of its larger
side. -/
@[simp]
theorem indepNum_completeBipartiteGraph :
    (completeBipartiteGraph α β).indepNum = max (Fintype.card α) (Fintype.card β) := by
  classical
  have hl : #(Finset.univ.map .inl : Finset (α ⊕ β)) = Fintype.card α := by simp
  have hr : #(Finset.univ.map .inr : Finset (α ⊕ β)) = Fintype.card β := by simp
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨s, hs⟩ := (completeBipartiteGraph α β).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    rcases isIndepSet_completeBipartiteGraph_iff.1 hs.isIndepSet with h | h
    · refine (Finset.card_le_card fun x hx ↦ ?_).trans (hl.trans_le (le_max_left _ _))
      obtain ⟨a, rfl⟩ := h hx
      simp
    · refine (Finset.card_le_card fun x hx ↦ ?_).trans (hr.trans_le (le_max_right _ _))
      obtain ⟨b, rfl⟩ := h hx
      simp
  · exact hl ▸ IsIndepSet.card_le_indepNum
      (isIndepSet_completeBipartiteGraph_iff.2 (.inl (by simp)))
  · exact hr ▸ IsIndepSet.card_le_indepNum
      (isIndepSet_completeBipartiteGraph_iff.2 (.inr (by simp)))

/-- In `completeBipartiteGraph α β` a vertex of `α` has degree `|β|`. -/
@[simp]
theorem degree_completeBipartiteGraph_inl (a : α) :
    (completeBipartiteGraph α β).degree (.inl a) = Fintype.card β := by
  rw [← ncard_neighborSet, show (completeBipartiteGraph α β).neighborSet (.inl a) = Set.range .inr
    by ext (_ | _) <;> simp, Set.ncard_range_of_injective Sum.inr_injective,
    Nat.card_eq_fintype_card]

/-- In `completeBipartiteGraph α β` a vertex of `β` has degree `|α|`. -/
@[simp]
theorem degree_completeBipartiteGraph_inr (b : β) :
    (completeBipartiteGraph α β).degree (.inr b) = Fintype.card α := by
  rw [← ncard_neighborSet, show (completeBipartiteGraph α β).neighborSet (.inr b) = Set.range .inl
    by ext (_ | _) <;> simp, Set.ncard_range_of_injective Sum.inl_injective,
    Nat.card_eq_fintype_card]

/-- `K_{m,m}` is `m`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph (h : Fintype.card α = Fintype.card β) :
    (completeBipartiteGraph α β).IsRegularOfDegree (Fintype.card α) := by
  rintro (a | b) <;> simp [h]

/-- When both sides are nonempty, the maximum degree of `completeBipartiteGraph α β` is the size
of its larger side. -/
@[simp]
theorem maxDegree_completeBipartiteGraph [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).maxDegree = max (Fintype.card α) (Fintype.card β) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨b⟩ := ‹Nonempty β›
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ ?_) (max_le ?_ ?_)
  · rintro (a | b) <;> simp
  · simpa using (completeBipartiteGraph α β).degree_le_maxDegree (.inr b)
  · simpa using (completeBipartiteGraph α β).degree_le_maxDegree (.inl a)

end CompleteBipartite

/-- A complete bipartite graph with both sides nonempty is connected. -/
theorem connected_completeBipartiteGraph (α β : Type*) [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  have hr (b : β) : (completeBipartiteGraph α β).Reachable (.inl a₀) (.inr b) :=
    Adj.reachable (by simp)
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl a₀, ?_⟩
  rintro (a | b)
  · exact (hr b₀).trans (Adj.reachable (by simp))
  · exact hr b

/-- **A `k`-regular bipartite graph on `2k` vertices is `K_{k,k}`**: each colour class has `k`
vertices, and each vertex is adjacent to all `k` vertices of the other class. -/
theorem IsRegularOfDegree.nonempty_iso_completeBipartiteGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsRegularOfDegree k) (hb : G.IsBipartite)
    (hV : Fintype.card V = 2 * k) {α β : Type*} [Fintype α] [Fintype β]
    (hα : Fintype.card α = k) (hβ : Fintype.card β = k) :
    Nonempty (G ≃g completeBipartiteGraph α β) := by
  classical
  obtain ⟨c⟩ := hb
  -- `s` is one colour class and `sᶜ` the other.
  set s : Finset V := {v | c v = 0}
  have hst : G.IsBipartiteWith ↑s ↑sᶜ :=
    { disjoint := by simp [Set.disjoint_left]
      mem_of_adj := fun v w h ↦ by
        have := c.valid h
        simp only [Finset.mem_coe, Finset.mem_compl, s, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega }
  -- Each colour class has `k` vertices, as both sides carry all `k |s| = k |sᶜ|` edges.
  have hsum := isBipartiteWith_sum_degrees_eq hst
  simp only [hG.degree_eq, Finset.sum_const, smul_eq_mul] at hsum
  have hcard : #s + #sᶜ = 2 * k := by rw [Finset.card_add_card_compl, hV]
  have hs : #s = k ∧ #sᶜ = k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · have := Nat.eq_of_mul_eq_mul_right hk hsum; omega
  -- A vertex of one class has `k` neighbours, all in the other class, so it is adjacent to
  -- every vertex there.
  have hadj (v w : V) : G.Adj v w ↔ (v ∈ s ↔ w ∉ s) := by
    by_cases hv : v ∈ s
    · have hN : G.neighborFinset v = sᶜ :=
        Finset.eq_of_subset_of_card_le (isBipartiteWith_neighborFinset_subset hst hv)
          (by rw [card_neighborFinset_eq_degree, hG.degree_eq, hs.2])
      rw [← mem_neighborFinset, hN, Finset.mem_compl]; tauto
    · have hN : G.neighborFinset v = s :=
        Finset.eq_of_subset_of_card_le
          (isBipartiteWith_neighborFinset_subset' hst (by simpa using hv))
          (by rw [card_neighborFinset_eq_degree, hG.degree_eq, hs.1])
      rw [← mem_neighborFinset, hN]; tauto
  let f : G ≃g completeBipartiteGraph {v // v ∈ s} {v // v ∉ s} :=
    { toEquiv := (Equiv.sumCompl (· ∈ s)).symm
      map_rel_iff' := fun {v w} ↦ by
        by_cases hv : v ∈ s <;> by_cases hw : w ∈ s <;>
          simp [Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, hv, hw,
            hadj] }
  have h1 : Fintype.card {v // v ∈ s} = Fintype.card α := by simp [hs.1, hα]
  have h2 : Fintype.card {v // v ∉ s} = Fintype.card β := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  exact ⟨f.trans (completeBipartiteGraphCongr (Fintype.equivOfCardEq h1)
    (Fintype.equivOfCardEq h2))⟩

/-- In a graph coloured by `Bool`, the distance between two reachable vertices is even exactly
when they have the same colour. -/
theorem Coloring.even_dist_iff {G : SimpleGraph V} (c : G.Coloring Bool) {u v : V}
    (h : G.Reachable u v) :
    Even (G.dist u v) ↔ (c u ↔ c v) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  rw [← hp, c.even_length_iff_congr]

/-- Two reachable vertices at even distance in a graph coloured by `Bool` have the same colour. -/
theorem Coloring.eq_of_even_dist {G : SimpleGraph V} (c : G.Coloring Bool) {u v : V}
    (huv : G.Reachable u v) (h : Even (G.dist u v)) : c u = c v := by
  simpa using (c.even_dist_iff huv).1 h

/-- Two distinct neighbours of a vertex in a graph coloured by `Bool` are at distance `2`. -/
theorem Coloring.dist_eq_two_of_adj {G : SimpleGraph V} (c : G.Coloring Bool) {p q L : V}
    (hpq : p ≠ q) (hpL : G.Adj p L) (hqL : G.Adj q L) : G.dist p q = 2 := by
  refine dist_eq_two_of_adj_of_not_adj hpq (fun h ↦ ?_) hpL hqL
  have h1 := c.valid h
  have h2 := c.valid hpL
  have h3 := c.valid hqL
  revert h1 h2 h3
  cases c p <;> cases c q <;> cases c L <;> simp

/-- In a graph coloured by `Bool`, two vertices at distance `2` have the same colour. -/
theorem Coloring.eq_of_dist_eq_two {G : SimpleGraph V} (c : G.Coloring Bool) {p q : V}
    (h : G.dist p q = 2) :
    c p = c q := by
  have := (c.even_dist_iff (Reachable.of_dist_ne_zero (u := p) (v := q) (by rw [h]; decide))).1
    (by rw [h]; decide)
  simpa using this

/-- In a `2`-colourable graph, two adjacent vertices `v` and `w`, with `v` reachable from `x`, lie
at different distances from `x`. -/
theorem Colorable.dist_ne_of_adj {G : SimpleGraph V} (hG : G.Colorable 2) {x v w : V}
    (h : G.Adj v w) (hr : G.Reachable x v) : G.dist x v ≠ G.dist x w := by
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hG.some
  intro hd
  have hv := c.even_dist_iff hr
  rw [hd, c.even_dist_iff (hr.trans h.reachable)] at hv
  exact c.valid h (by rw [Bool.eq_iff_iff]; tauto)

/-- In a `2`-colourable graph, the distances from `u` of two adjacent vertices `v` and `w`, with `v`
reachable from `u`, differ by exactly `1`. -/
theorem Colorable.dist_eq_dist_add_one_of_adj_of_reachable {G : SimpleGraph V}
    (hG : G.Colorable 2) (u : V) {v w : V} (hadj : G.Adj v w) (hreach : G.Reachable u v) :
    G.dist u v = G.dist u w + 1 ∨ G.dist u w = G.dist u v + 1 := by
  have hne := hG.dist_ne_of_adj hadj hreach
  have := hadj.diff_dist_adj (u := u)
  omega

end SimpleGraph

namespace SimpleGraph.Coloring

variable {V : Type*} {G : SimpleGraph V}

/-- In a graph coloured by `Bool`, adjacent vertices have opposite colours. -/
theorem eq_not_of_adj (c : G.Coloring Bool) {x y : V} (h : G.Adj x y) : c y = !c x :=
  Bool.eq_not.2 (c.valid h).symm

/-- In a graph coloured by `Bool`, the number of neighbours of `x` in the colour class not
containing `x` is the degree of `x`. -/
theorem natCard_adj_eq_degree (c : G.Coloring Bool) {b : Bool} {x : V} [Fintype (G.neighborSet x)]
    (hx : c x ≠ b) : Nat.card {y : {y // c y = b} // G.Adj x y} = G.degree x := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype fun h ↦
      (c.eq_not_of_adj h).trans (Bool.eq_not.2 hx.symm).symm),
    ← G.ncard_neighborSet x, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ (G.mem_neighborSet x y).symm)

/-- In a graph coloured by `Bool`, the number of common neighbours of `x` and `y` in the colour
class not containing `x` is the number of all common neighbours of `x` and `y`. -/
theorem natCard_adj_adj_eq_ncard_commonNeighbors (c : G.Coloring Bool) {b : Bool} {x : V}
    (hx : c x ≠ b) (y : V) :
    Nat.card {z : {z // c z = b} // G.Adj x z ∧ G.Adj y z} = (G.commonNeighbors x y).ncard := by
  have hb {z : V} (h : G.Adj x z ∧ G.Adj y z) : c z = b :=
    (c.eq_not_of_adj h.1).trans (Bool.eq_not.2 hx.symm).symm
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype hb), ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ G.mem_commonNeighbors.symm)

/-- **A preconnected graph has at most two colourings by `Bool`**: any two of them agree, or are
exchanged by `not`. -/
theorem eq_or_eq_recolorOfEquiv_boolNot (hG : G.Preconnected) (c c' : G.Coloring Bool) :
    c' = c ∨ c' = G.recolorOfEquiv Equiv.boolNot c := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u⟩⟩
  · exact Or.inl (DFunLike.ext _ _ isEmptyElim)
  -- Whether a vertex has the colour of `u` is read off the parity of a walk from `u`, so it is the
  -- same for both colourings.
  have key (v : V) : (c u = c v ↔ c' u = c' v) := by
    obtain ⟨p⟩ := hG u v
    have h := (c.even_length_iff_congr p).symm.trans (c'.even_length_iff_congr p)
    simpa only [Bool.coe_iff_coe] using h
  by_cases hu : c' u = c u
  · refine Or.inl (DFunLike.ext _ _ fun v ↦ ?_)
    have hv := key v
    clear key
    revert hu hv
    generalize c u = a, c v = b, c' u = a', c' v = b'
    decide +revert
  · refine Or.inr (DFunLike.ext _ _ fun v ↦ ?_)
    have hv := key v
    clear key
    suffices c' v = !c v by simpa using this
    revert hu hv
    generalize c u = a, c v = b, c' u = a', c' v = b'
    decide +revert

/-- **An endomorphism of a preconnected graph preserves or exchanges a two-colouring**: either every
vertex keeps its colour, or every vertex changes colour. -/
theorem forall_apply_eq_or_forall_apply_eq_not (hG : G.Preconnected) (c : G.Coloring Bool)
    (f : G →g G) : (∀ v, c (f v) = c v) ∨ ∀ v, c (f v) = !c v := by
  rcases c.eq_or_eq_recolorOfEquiv_boolNot hG (c.comp f) with h | h
  · exact Or.inl fun v ↦ DFunLike.congr_fun h v
  · exact Or.inr fun v ↦ by simpa using DFunLike.congr_fun h v

/-- On a preconnected graph, an endomorphism keeping the colour of one vertex keeps the colour of
every vertex. -/
theorem forall_apply_eq_of_apply_eq (hG : G.Preconnected) (c : G.Coloring Bool) (f : G →g G)
    {v : V} (hv : c (f v) = c v) (w : V) : c (f w) = c w :=
  (c.forall_apply_eq_or_forall_apply_eq_not hG f).resolve_right (fun h ↦ by simp [h] at hv) w

/-- On a preconnected graph, an endomorphism changing the colour of one vertex changes the colour of
every vertex. -/
theorem forall_apply_eq_not_of_apply_ne (hG : G.Preconnected) (c : G.Coloring Bool) (f : G →g G)
    {v : V} (hv : c (f v) ≠ c v) (w : V) : c (f w) = !c w :=
  (c.forall_apply_eq_or_forall_apply_eq_not hG f).resolve_left (fun h ↦ hv (h v)) w

/-- Given a two-colouring `c₀` of `G`, the two-colourings of `G` correspond to the sets of vertices
that no edge of `G` leaves: to `c` corresponds the set where `c` agrees with `c₀`. -/
noncomputable def agreementEquiv (c₀ : G.Coloring Bool) :
    G.Coloring Bool ≃ {s : Set V // ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w} where
  toFun c := ⟨{v | c v = c₀ v}, fun v hv w hw h ↦ hw <| by
    have hc := c.valid h
    have hc₀ := c₀.valid h
    rw [Set.mem_ofPred_eq] at hv ⊢
    rw [← Bool.eq_not] at hc hc₀
    exact Bool.not_inj (hc.symm.trans (hv.trans hc₀))⟩
  invFun s := open scoped Classical in
    Coloring.mk (fun v ↦ if v ∈ s.val then c₀ v else !c₀ v) fun {v w} h ↦ by
      have hc := c₀.valid h
      have hvw := s.property v
      have hwv := s.property w
      by_cases hv : v ∈ s.val <;> by_cases hw : w ∈ s.val
      · simpa [hv, hw] using hc
      · exact (hvw hv w hw h).elim
      · exact (hwv hw v hv h.symm).elim
      · simpa [hv, hw] using hc
  left_inv c := DFunLike.ext _ _ fun v ↦ by
    by_cases hv : c v = c₀ v
    · simp [Coloring.mk, hv]
    · simp [Coloring.mk, Bool.eq_not.2 hv]
  right_inv s := by
    ext v
    simp [Coloring.mk]

/-- The set corresponding to a two-colouring `c` is the set of vertices where `c` agrees with
`c₀`. -/
@[simp]
theorem mem_agreementEquiv (c₀ c : G.Coloring Bool) {v : V} :
    v ∈ (c₀.agreementEquiv c).val ↔ c v = c₀ v :=
  Iff.rfl

/-- The two-colouring corresponding to a set `s` has the colours of `c₀` on `s` and the opposite
colours off `s`. -/
@[simp]
theorem agreementEquiv_symm_apply (c₀ : G.Coloring Bool)
    (s : {s : Set V // ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w}) (v : V) [Decidable (v ∈ s.val)] :
    c₀.agreementEquiv.symm s v = if v ∈ s.val then c₀ v else !c₀ v := by
  have h := c₀.mem_agreementEquiv (c₀.agreementEquiv.symm s) (v := v)
  rw [Equiv.apply_symm_apply] at h
  split_ifs with hv
  · exact h.1 hv
  · exact Bool.eq_not.2 (h.not.1 hv)

variable {n : ℕ}

open Fin.NatCast in
/-- Moving `m` steps around a two-coloured cycle keeps the colour exactly when `m` is even; this
is `SimpleGraph.Coloring.cycleGraph_apply_add_eq_iff_even_val` before reducing `m` modulo the
length. -/
private theorem apply_add_natCast_eq_iff_even (c : (cycleGraph (n + 2)).Coloring Bool)
    (v : Fin (n + 2)) (m : ℕ) : c (v + (m : Fin (n + 2))) = c v ↔ Even m := by
  -- The colours of the first `m + 1` nodes from `v` alternate, as consecutive nodes are adjacent.
  have h := Fin.apply_eq_apply_zero_iff_even (b := fun t : Fin (m + 1) ↦ c (v + (t : ℕ)))
    (fun t ↦ by
      have hadj : (cycleGraph (n + 2)).Adj (v + (t : ℕ)) (v + (t : ℕ) + 1) := by
        simp [cycleGraph_adj]
      simpa [add_assoc] using c.valid hadj) (Fin.last m)
  simpa using h

/-- **Colours along a cycle alternate**: in a two-colouring of a cycle graph, moving `k` steps
around the cycle keeps the colour exactly when `k` is even. -/
theorem cycleGraph_apply_add_eq_iff_even_val {n : ℕ} (c : (cycleGraph n).Coloring Bool)
    (v k : Fin n) : c (v + k) = c v ↔ Even k.val := by
  match n, c, v, k with
  | 0, _, v, _ => exact v.elim0
  | 1, _, _, k => simp [Subsingleton.elim k 0]
  | n + 2, c, v, k =>
    have h := c.apply_add_natCast_eq_iff_even v k.val
    rwa [Fin.cast_val_eq_self] at h

/-- In a two-colouring of a cycle graph, moving `k` steps around the cycle changes the colour
exactly when `k` is odd. -/
theorem cycleGraph_apply_add_eq_not_iff_odd_val {n : ℕ} (c : (cycleGraph n).Coloring Bool)
    (v k : Fin n) : c (v + k) = !c v ↔ Odd k.val := by
  rw [Bool.eq_not_iff, ← Nat.not_even_iff_odd, ← c.cycleGraph_apply_add_eq_iff_even_val v k]

/-- In a two-colouring of a cycle graph, two vertices have the same colour exactly when the number
of steps from the second to the first is even. -/
theorem cycleGraph_apply_eq_apply_iff_even_val_sub {n : ℕ} (c : (cycleGraph n).Coloring Bool)
    (u v : Fin n) : c u = c v ↔ Even (u - v).val := by
  obtain _ | n := n
  · exact u.elim0
  · rw [← c.cycleGraph_apply_add_eq_iff_even_val v (u - v), add_sub_cancel]

/-- **Which endomorphisms of a cycle graph preserve a two-colouring**: an endomorphism preserves the
colours exactly when it moves the vertex `0` an even number of steps. The rotation
`TauCeti.cycleGraphAddRightIso k` and the reflection `TauCeti.cycleGraphSubLeftIso k` therefore
preserve the colours exactly when `k` is even. -/
theorem cycleGraph_forall_apply_eq_iff_even_val_apply_zero {n : ℕ} [NeZero n]
    (c : (cycleGraph n).Coloring Bool) (f : cycleGraph n →g cycleGraph n) :
    (∀ v, c (f v) = c v) ↔ Even (f 0).val := by
  have h := c.cycleGraph_apply_eq_apply_iff_even_val_sub (f 0) 0
  rw [sub_zero] at h
  exact ⟨fun hf ↦ h.mp (hf 0), fun h0 ↦ c.forall_apply_eq_of_apply_eq preconnected_cycleGraph f
    (h.mpr h0)⟩

/-- **Which endomorphisms of a cycle graph exchange the colours of a two-colouring**: an
endomorphism exchanges the colours exactly when it moves the vertex `0` an odd number of steps. -/
theorem cycleGraph_forall_apply_eq_not_iff_odd_val_apply_zero {n : ℕ} [NeZero n]
    (c : (cycleGraph n).Coloring Bool) (f : cycleGraph n →g cycleGraph n) :
    (∀ v, c (f v) = !c v) ↔ Odd (f 0).val := by
  have h := c.cycleGraph_apply_add_eq_not_iff_odd_val 0 (f 0)
  rw [zero_add] at h
  exact ⟨fun hf ↦ h.mp (hf 0), fun h0 ↦ c.forall_apply_eq_not_of_apply_ne preconnected_cycleGraph f
    (Bool.eq_not_iff.mp (h.mpr h0))⟩

end SimpleGraph.Coloring
