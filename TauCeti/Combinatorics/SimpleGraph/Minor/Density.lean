/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Minor.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Dense graphs have complete minors

A finite graph with sufficiently many edges per vertex has a given complete graph as a minor. This
file proves the exponential bound of Mader: `2 ^ (t - 3)` edges per vertex force a `K_t` minor, and
hence a minor isomorphic to any given graph on `t` vertices.

## Main results

* `SimpleGraph.exists_connected_induce_forall_le_ncard_neighborSet_inter`: if `G` has at least `m`
  edges per vertex, with `m ≥ 1`, then some connected set of vertices dominates a nonempty set,
  disjoint from it, that induces a subgraph of minimum degree at least `m`.
* `SimpleGraph.isMinor_top_of_two_pow_mul_natCard_le`: **Mader's bound** for `K_t` minors.
* `SimpleGraph.isMinor_of_two_pow_mul_natCard_le`: the same bound for an arbitrary graph on `t`
  vertices.

## Implementation notes

The usual proof contracts a maximal connected set `T` for which the contracted graph still has at
least `m` edges per vertex. Here the contracted graph is not formed: a finite set `B` of vertices
outside `T` is carried along, and the edges of the contracted graph are the edges inside `B`
together with one edge for each vertex of `B` that has a neighbour in `T`.

## References

* R. Diestel, *Graph Theory*, 6th edition, Springer, Proposition 7.2.1.
* W. Mader, *Homomorphieeigenschaften und mittlere Kantendichte von Graphen*, Math. Ann. 174
  (1967), 265–268.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-- Moving a vertex `x ∈ B` with a neighbour in `T` from `B` to `T`: the vertices of `B` with a
neighbour in `T` lose `x` and gain the other neighbours of `x` in `B`. -/
private theorem card_filter_exists_adj_add_card_filter_adj [DecidableEq V] [DecidableRel G.Adj]
    {x : V} {B : Finset V} {T : Set V} [DecidablePred fun y ↦ ∃ u ∈ T, G.Adj u y]
    [DecidablePred fun y ↦ ∃ u ∈ T ∪ {x}, G.Adj u y] (hxB : x ∈ B) (hxT : ∃ u ∈ T, G.Adj u x) :
    #{y ∈ B | ∃ u ∈ T, G.Adj u y} + #{y ∈ B.erase x | G.Adj x y} =
      #{y ∈ B.erase x | ∃ u ∈ T ∪ {x}, G.Adj u y} + 1 +
        #{y ∈ B | (∃ u ∈ T, G.Adj u y) ∧ G.Adj x y} := by
  have hunion : {y ∈ B.erase x | ∃ u ∈ T ∪ {x}, G.Adj u y} =
      {y ∈ B | ∃ u ∈ T, G.Adj u y}.erase x ∪ {y ∈ B.erase x | G.Adj x y} := by
    ext y
    simp only [mem_filter, mem_erase, mem_union, Set.mem_union, Set.mem_singleton_iff,
      or_and_right, exists_or, exists_eq_left]
    rw [and_or_left, and_assoc]
  have hinter : {y ∈ B | ∃ u ∈ T, G.Adj u y}.erase x ∩ {y ∈ B.erase x | G.Adj x y} =
      {y ∈ B | (∃ u ∈ T, G.Adj u y) ∧ G.Adj x y} := by
    ext y
    have hne : G.Adj x y → y ≠ x := fun h ↦ h.ne'
    simp only [mem_inter, mem_filter, mem_erase]
    tauto
  have hcard := card_union_add_card_inter ({y ∈ B | ∃ u ∈ T, G.Adj u y}.erase x)
    {y ∈ B.erase x | G.Adj x y}
  have hx : x ∈ ({y ∈ B | ∃ u ∈ T, G.Adj u y} : Finset V) := mem_filter.2 ⟨hxB, hxT⟩
  have herase := card_erase_add_one hx
  rw [hinter] at hcard
  rw [hunion]
  omega

/-- Let `T` be a connected set disjoint from a finite set `B` of vertices. Contract `T` to one
vertex and discard the vertices outside `T ∪ B`. If the resulting graph, on `#B + 1` vertices, has
at least `m ≥ 1` edges per vertex, then some connected set dominates a nonempty set, disjoint from
it, in which every vertex has at least `m` neighbours. -/
private theorem exists_connected_of_mul_card_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {m : ℕ} (hm : 1 ≤ m) (B : Finset V) (T : Set V) [DecidablePred fun x ↦ ∃ u ∈ T, G.Adj u x]
    (hT : (G.induce T).Connected) (hdis : Disjoint T B)
    (hB : m * (#B + 1) ≤ #(G.edgeFinset ∩ B.sym2) + #{x ∈ B | ∃ u ∈ T, G.Adj u x}) :
    ∃ (T : Set V) (N : Finset V), (G.induce T).Connected ∧ Disjoint T N ∧ N.Nonempty ∧
      (∀ x ∈ N, ∃ u ∈ T, G.Adj u x) ∧ ∀ x ∈ N, m ≤ #{y ∈ N | G.Adj x y} := by
  classical
  induction hn : #B using Nat.strong_induction_on generalizing B T with
  | _ n ih =>
    subst hn
    set N : Finset V := {x ∈ B | ∃ u ∈ T, G.Adj u x} with hN
    rcases N.eq_empty_or_nonempty with hN0 | hN0
    · -- no vertex of `B` has a neighbour in `T`: start again from a vertex of `B`
      rw [hN0, card_empty, add_zero] at hB
      obtain ⟨v, hv⟩ : B.Nonempty := by
        rw [← ne_empty_iff_nonempty]
        rintro rfl
        simp at hB
        omega
      have hcard := card_erase_add_one hv
      refine ih _ (by omega) (B.erase v) {v} (by simp) (by simp) ?_ rfl
      have h := card_edgeFinset_inter_sym2_insert (G := G) (notMem_erase v B)
      rw [insert_erase hv] at h
      simp only [Set.mem_singleton_iff, exists_eq_left]
      rw [← h, hcard]
      exact (Nat.mul_le_mul_left m (Nat.le_succ _)).trans hB
    by_cases hdeg : ∀ x ∈ N, m ≤ #{y ∈ N | G.Adj x y}
    · exact ⟨T, N, hT, hdis.mono_right (coe_subset.2 (filter_subset _ _)), hN0,
        fun x hx ↦ (mem_filter.1 hx).2, hdeg⟩
    -- otherwise move to `T` a vertex `x` with fewer than `m` neighbours in `N`
    push Not at hdeg
    obtain ⟨x, hxN, hx⟩ := hdeg
    obtain ⟨hxB, u, hu, hux⟩ := mem_filter.1 hxN
    have hcard := card_erase_add_one hxB
    refine ih _ (by omega) (B.erase x) (T ∪ {x})
      (connected_induce_union hT.preconnected (by simp) hu rfl hux) ?_ ?_ rfl
    · rw [Set.disjoint_union_left]
      exact ⟨hdis.mono_right (coe_subset.2 (erase_subset _ _)), by simp⟩
    have hE := card_edgeFinset_inter_sym2_insert (G := G) (notMem_erase x B)
    rw [insert_erase hxB] at hE
    have hN' := card_filter_exists_adj_add_card_filter_adj hxB ⟨u, hu, hux⟩
    rw [← hN] at hN'
    rw [hN, filter_filter] at hx
    rw [Nat.mul_succ] at hB
    rw [hcard]
    omega

/-- Let `G` be a finite graph with at least one vertex and at least `m ≥ 1` times as many edges as
vertices. Then there are disjoint sets `T` and `N` of vertices such that `T` is connected, `N` is
nonempty, every vertex of `N` has a neighbour in `T`, and every vertex of `N` has at least `m`
neighbours in `N`. -/
theorem exists_connected_induce_forall_le_ncard_neighborSet_inter [Finite V] [Nonempty V] {m : ℕ}
    (hm : 1 ≤ m) (h : m * Nat.card V ≤ G.edgeSet.ncard) :
    ∃ T N : Set V, (G.induce T).Connected ∧ Disjoint T N ∧ N.Nonempty ∧
      (∀ x ∈ N, ∃ u ∈ T, G.Adj u x) ∧ ∀ x ∈ N, m ≤ (G.neighborSet x ∩ N).ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨T, N, hT, hdis, hN, hadj, hdeg⟩ :=
    exists_connected_of_mul_card_le (G := G) hm (univ.erase v) {v} (by simp) (by simp) <| by
      have hE := card_edgeFinset_inter_sym2_insert (G := G) (notMem_erase v univ)
      rw [insert_erase (mem_univ v), sym2_univ, inter_univ] at hE
      simp only [Set.mem_singleton_iff, exists_eq_left]
      rwa [← hE, card_erase_add_one (mem_univ v), card_univ, ← Nat.card_eq_fintype_card,
        ← Set.ncard_coe_finset, coe_edgeFinset]
  refine ⟨T, N, hT, hdis, hN, hadj, fun x hx ↦ (hdeg x hx).trans_eq ?_⟩
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]

/-- **Mader's bound.** A finite graph with at least one vertex and at least `2 ^ (t - 3)` times as
many edges as vertices has a `K_t` minor. For `t ≤ 3` the hypothesis asks for at least as many edges
as vertices. -/
theorem isMinor_top_of_two_pow_mul_natCard_le [Finite V] [Nonempty V] {t : ℕ}
    (h : 2 ^ (t - 3) * Nat.card V ≤ G.edgeSet.ncard) : G.IsMinor (⊤ : SimpleGraph (Fin t)) := by
  -- it suffices to treat `t = s + 3`
  suffices H : ∀ (s : ℕ) {V : Type _} {G : SimpleGraph V} [Finite V] [Nonempty V],
      2 ^ s * Nat.card V ≤ G.edgeSet.ncard → G.IsMinor (⊤ : SimpleGraph (Fin (s + 3))) from
    (H (t - 3) h).of_top (Fin.castLEEmb (by omega))
  intro s
  induction s with
  | zero =>
    intro V G _ _ h
    refine isMinor_top_fin_three_iff_not_isAcyclic.2 fun hG ↦ ?_
    have := hG.ncard_edgeSet_add_one_le_card
    omega
  | succ s ih =>
    intro V G _ _ h
    classical
    obtain ⟨T, N, hT, hdis, hN, hadj, hdeg⟩ :=
      exists_connected_induce_forall_le_ncard_neighborSet_inter Nat.one_le_two_pow h
    have := hN.to_subtype
    have := Fintype.ofFinite N
    refine (ih (V := N) (G := G.induce N) ?_).top_fin_succ hT hdis hadj
    -- the degrees in `N` sum to twice the number of edges inside `N`
    have hdeg' (x : N) : 2 ^ (s + 1) ≤ (G.induce N).degree x := by
      have himage : G.neighborSet x ∩ N = Subtype.val '' (G.induce N).neighborSet x := by
        ext y
        simp [and_comm]
      refine (hdeg x x.property).trans_eq ?_
      rw [himage, Set.ncard_image_of_injective _ Subtype.val_injective,
        ← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    have hsum := card_nsmul_le_sum univ _ _ fun x _ ↦ hdeg' x
    rw [sum_degrees_eq_twice_card_edges, card_univ, ← Nat.card_eq_fintype_card,
      ← Set.ncard_coe_finset, coe_edgeFinset, smul_eq_mul, pow_succ] at hsum
    linarith

/-- **Mader's bound** for an arbitrary excluded graph. A finite graph with at least one vertex and
at least `2 ^ (t - 3)` times as many edges as vertices has every graph on `t` vertices as a
minor. -/
theorem isMinor_of_two_pow_mul_natCard_le [Finite V] [Nonempty V] [Finite W] (H : SimpleGraph W)
    (h : 2 ^ (Nat.card W - 3) * Nat.card V ≤ G.edgeSet.ncard) : G.IsMinor H :=
  (isMinor_top_of_two_pow_mul_natCard_le h).of_top (Finite.equivFin W).toEmbedding

end SimpleGraph
