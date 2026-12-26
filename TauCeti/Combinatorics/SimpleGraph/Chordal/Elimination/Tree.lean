/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Combinatorics.SimpleGraph.Chordal.FilledGraph

/-!
# The elimination tree

The elimination tree of a graph `G` on `Fin n` records the dependencies between the columns of
the Cholesky factor of a sparse matrix with graph `G`. The parent of a vertex `j` is the least
neighbour of `j` in the filled graph of `G` that is larger than `j`
(`SimpleGraph.IsEtreeParent G j i` says that `i` is the parent of `j`); a vertex without larger
neighbours in the filled graph is a root, so the tree is a forest in general. Ancestors are
expressed by the transitive closure `Relation.TransGen (G.IsEtreeParent)` and its reflexive
version.

Liu's theorem says that every edge `{i, k}` of the filled graph with `i < k` joins `i` to one
of its proper ancestors `k`. The row subtree theorem describes the filled graph through the
tree: the smaller neighbours of `k` in the filled graph are exactly the vertices below `k` on the
tree paths that start at the smaller neighbours of `k` in `G`. In matrix terms, the structure of
row `k` of the factor is the union of the tree paths from the nonzeros of row `k` of the matrix
up to `k`.

## Main definitions

* `SimpleGraph.IsEtreeParent G j i`: `i` is the parent of `j` in the elimination tree of `G`.

## Main results

* `SimpleGraph.IsEtreeParent.eq`: a vertex has at most one parent.
* `SimpleGraph.exists_isEtreeParent_iff`: a vertex has a parent exactly when it has a larger
  neighbour in the filled graph.
* `SimpleGraph.transGen_isEtreeParent_of_adj`: **Liu's theorem**.
* `SimpleGraph.forall_isEtreeParent_lt_iff`: a labelling increases from every vertex to its parent
  exactly when it increases along every edge of the filled graph.
* `SimpleGraph.filledGraph_adj_of_reflTransGen_isEtreeParent`: the vertices below `k` on the tree
  path from a smaller neighbour of `k` in the filled graph are neighbours of `k` in the filled
  graph.
* `SimpleGraph.exists_adj_reflTransGen_isEtreeParent_of_filledGraph_adj`: a neighbour of `k` in
  the filled graph is an ancestor of, or equal to, a neighbour of `k` in `G`.
* `SimpleGraph.rowStructure_iff`: **the row subtree theorem**.

## References

* T. A. Davis, S. Rajamanickam and W. M. Sid-Lakhdar, *A survey of direct methods for sparse
  linear systems*, Acta Numerica 25 (2016), 383–566, Sections 4.1 and 4.2.1, pp. 397–399.
* J. W. H. Liu, *The role of elimination trees in sparse factorization*, SIAM J. Matrix Anal.
  Appl. 11 (1990), 134–172.
-/

public section

namespace SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)} {i i' j k : Fin n}

/-- `G.IsEtreeParent j i` says that `i` is the **parent** of `j` in the elimination tree of `G`:
the least neighbour of `j` in the filled graph of `G` that is larger than `j`. A vertex with no
larger neighbour in the filled graph has no parent: it is a root. -/
def IsEtreeParent (G : SimpleGraph (Fin n)) (j i : Fin n) : Prop :=
  j < i ∧ G.filledGraph.Adj j i ∧ ∀ i', j < i' → G.filledGraph.Adj j i' → i ≤ i'

/-- The parent of `j` is the least neighbour of `j` in the filled graph that is larger than
`j`. -/
theorem isEtreeParent_iff :
    G.IsEtreeParent j i ↔
      j < i ∧ G.filledGraph.Adj j i ∧ ∀ i', j < i' → G.filledGraph.Adj j i' → i ≤ i' :=
  Iff.rfl

namespace IsEtreeParent

/-- A vertex is smaller than its parent. -/
theorem lt (h : G.IsEtreeParent j i) : j < i :=
  (isEtreeParent_iff.1 h).1

/-- A vertex is adjacent to its parent in the filled graph. -/
theorem adj (h : G.IsEtreeParent j i) : G.filledGraph.Adj j i :=
  (isEtreeParent_iff.1 h).2.1

/-- The parent of `j` is at most every larger neighbour of `j` in the filled graph. -/
theorem le_of_adj (h : G.IsEtreeParent j i) (hj : j < i') (hadj : G.filledGraph.Adj j i') :
    i ≤ i' :=
  (isEtreeParent_iff.1 h).2.2 i' hj hadj

/-- A vertex has at most one parent. -/
protected theorem eq (h : G.IsEtreeParent j i) (h' : G.IsEtreeParent j i') : i = i' :=
  le_antisymm (h.le_of_adj h'.lt h'.adj) (h'.le_of_adj h.lt h.adj)

end IsEtreeParent

/-- A vertex with a larger neighbour `k` in the filled graph has a parent, which is at most
`k`. -/
theorem exists_isEtreeParent_le_of_adj (hjk : j < k) (h : G.filledGraph.Adj j k) :
    ∃ i, G.IsEtreeParent j i ∧ i ≤ k := by
  obtain ⟨i, ⟨hji, hadj⟩, hmin⟩ :=
    wellFounded_lt.has_min {i | j < i ∧ G.filledGraph.Adj j i} ⟨k, hjk, h⟩
  exact ⟨i, isEtreeParent_iff.2 ⟨hji, hadj, fun i' hi' hadj' ↦ not_lt.1 (hmin i' ⟨hi', hadj'⟩)⟩,
    not_lt.1 (hmin k ⟨hjk, h⟩)⟩

/-- A vertex has a parent in the elimination tree exactly when it has a larger neighbour in the
filled graph. -/
theorem exists_isEtreeParent_iff :
    (∃ i, G.IsEtreeParent j i) ↔ ∃ i, j < i ∧ G.filledGraph.Adj j i :=
  ⟨fun ⟨i, h⟩ ↦ ⟨i, h.lt, h.adj⟩, fun ⟨_, hjk, h⟩ ↦
    (exists_isEtreeParent_le_of_adj hjk h).imp fun _ ↦ And.left⟩

/-- A vertex is at most each of its ancestors. -/
theorem le_of_reflTransGen_isEtreeParent (h : Relation.ReflTransGen G.IsEtreeParent j k) :
    j ≤ k := by
  induction h with
  | refl => exact le_rfl
  | tail _ hp ih => exact ih.trans hp.lt.le

/-- A vertex is smaller than each of its proper ancestors. -/
theorem lt_of_transGen_isEtreeParent (h : Relation.TransGen G.IsEtreeParent j k) : j < k := by
  obtain ⟨m, hjm, hmk⟩ := Relation.TransGen.tail'_iff.1 h
  exact (le_of_reflTransGen_isEtreeParent hjm).trans_lt hmk.lt

/-- **Liu's theorem**: an edge `{i, k}` of the filled graph with `i < k` makes `k` a proper
ancestor of `i` in the elimination tree. In particular every edge of `G` does, since the filled
graph contains `G`. -/
theorem transGen_isEtreeParent_of_adj (G : SimpleGraph (Fin n)) {i k : Fin n} (hik : i < k)
    (h : G.filledGraph.Adj i k) : Relation.TransGen G.IsEtreeParent i k := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    obtain ⟨p, hp, hpk⟩ := exists_isEtreeParent_le_of_adj hik h
    rcases hpk.eq_or_lt with rfl | hpk
    · exact .single hp
    -- The parent `p` of `i` and `k` are larger neighbours of `i`, so they are adjacent.
    · exact .head hp (ih p hp.lt hpk (filledGraph_adj_of_adj_of_adj hp.adj h hp.lt hik hpk.ne))

/-- A labelling `f` of the vertices increases from every vertex to its parent in the elimination
tree exactly when it increases along every edge of the filled graph, from the smaller endpoint to
the larger. -/
theorem forall_isEtreeParent_lt_iff {G : SimpleGraph (Fin n)} {α : Type*} [LT α]
    [IsTrans α (· < ·)] {f : Fin n → α} :
    (∀ i j, G.IsEtreeParent j i → f j < f i) ↔
      ∀ i k, i < k → G.filledGraph.Adj i k → f i < f k := by
  refine ⟨fun h i k hik hadj ↦ ?_, fun h i j hp ↦ h j i hp.lt hp.adj⟩
  have := (transGen_isEtreeParent_of_adj G hik hadj).lift (p := (· < ·)) f fun a b ↦ h b a
  rwa [Relation.transGen_eq_self] at this

/-- If `i` is adjacent to a larger vertex `k` in the filled graph, then so is every vertex below
`k` on the tree path that starts at `i`. -/
theorem filledGraph_adj_of_reflTransGen_isEtreeParent (h : G.filledGraph.Adj i k)
    (hij : Relation.ReflTransGen G.IsEtreeParent i j) (hjk : j < k) : G.filledGraph.Adj j k := by
  induction hij with
  | refl => exact h
  | @tail m j _ hp ih =>
    -- `j` is the parent of `m`, and `k` is another larger neighbour of `m`.
    have hmk : m < k := hp.lt.trans hjk
    exact filledGraph_adj_of_adj_of_adj hp.adj (ih hmk) hp.lt hmk hjk.ne

/-- A smaller neighbour `j` of `k` in the filled graph lies on the tree path that starts at some
neighbour `i` of `k` in `G`. -/
private theorem exists_adj_reflTransGen_isEtreeParent_of_lt (hjk : j < k)
    (h : G.filledGraph.Adj j k) :
    ∃ i, G.Adj i k ∧ Relation.ReflTransGen G.IsEtreeParent i j := by
  -- The graph `H` of the pairs with this property contains `G`, and the natural order is a
  -- perfect elimination ordering of it, so it contains the filled graph.
  let r : Fin n → Fin n → Prop := fun a b ↦
    a < b ∧ ∃ i, G.Adj i b ∧ Relation.ReflTransGen G.IsEtreeParent i a
  have key {v x y : Fin n} (hx : r v x) (hy : r v y) (hxy : x < y) : r x y := by
    obtain ⟨hvx, i₁, hi₁, h₁⟩ := hx
    obtain ⟨-, i₂, hi₂, h₂⟩ := hy
    have hadj := filledGraph_adj_of_reflTransGen_isEtreeParent (G.le_filledGraph hi₁) h₁ hvx
    exact ⟨hxy, i₂, hi₂, h₂.trans (transGen_isEtreeParent_of_adj G hvx hadj).to_reflTransGen⟩
  have hGH : G ≤ fromRel r := fun a b hab ↦ by
    rw [fromRel_adj]
    rcases hab.ne.lt_or_gt with hlt | hlt
    · exact ⟨hab.ne, .inl ⟨hlt, a, hab, .refl⟩⟩
    · exact ⟨hab.ne, .inr ⟨hlt, b, hab.symm, .refl⟩⟩
  have hH : (fromRel r).IsPerfectEliminationOrder (Equiv.refl (Fin n)) := by
    rw [isPerfectEliminationOrder_iff]
    intro v x y hx hy hvx hvy hxy
    rw [Equiv.refl_apply, Equiv.refl_apply] at hvx hvy
    rw [fromRel_adj] at hx hy ⊢
    have hx' : r v x := hx.2.resolve_right fun h' ↦ hvx.not_gt h'.1
    have hy' : r v y := hy.2.resolve_right fun h' ↦ hvy.not_gt h'.1
    rcases hxy.lt_or_gt with hlt | hlt
    · exact ⟨hxy, .inl (key hx' hy' hlt)⟩
    · exact ⟨hxy, .inr (key hy' hx' hlt)⟩
  have hjk' := filledGraph_le_of_isPerfectEliminationOrder hGH hH h
  rw [fromRel_adj] at hjk'
  exact (hjk'.2.resolve_right fun h' ↦ hjk.not_gt h'.1).2

/-- A neighbour `j` of `k` in the filled graph lies on the tree path that starts at some
neighbour `i` of `k` in `G`. The vertex `i` is at most `j`, by
`SimpleGraph.le_of_reflTransGen_isEtreeParent`; for `j < k` it is therefore a smaller neighbour
of `k` in `G`. -/
theorem exists_adj_reflTransGen_isEtreeParent_of_filledGraph_adj (h : G.filledGraph.Adj j k) :
    ∃ i, G.Adj i k ∧ Relation.ReflTransGen G.IsEtreeParent i j := by
  rcases h.ne.lt_or_gt with hjk | hkj
  · exact exists_adj_reflTransGen_isEtreeParent_of_lt hjk h
  -- For `k < j`, the first step of a fill path from `k` to `j` leads to `j` or to a vertex `m`
  -- smaller than `k`, and then `m` is below `k`, which is below `j`, in the tree.
  obtain ⟨-, w, hw⟩ := (filledGraph_adj_iff G k j).1 h.symm
  cases w with
  | nil => exact absurd hkj (lt_irrefl _)
  | @cons _ m _ hkm p =>
    rcases hw m (by simp) with hm | hm | ⟨hmk, -⟩
    · exact absurd hm.symm hkm.ne
    · exact ⟨m, hkm.symm, hm ▸ .refl⟩
    · exact ⟨m, hkm.symm, ((transGen_isEtreeParent_of_adj G hmk (G.le_filledGraph hkm.symm)).trans
        (transGen_isEtreeParent_of_adj G hkj h.symm)).to_reflTransGen⟩

/-- **The row subtree theorem.** The structure of row `k` of the factor, that is `k` together
with the smaller neighbours of `k` in the filled graph, is the union of the tree paths from the
smaller neighbours of `k` in `G` up to `k`: a vertex `j ≠ k` belongs to it exactly when it lies
on the tree path from some smaller neighbour `i` of `k` in `G` to `k`. -/
theorem rowStructure_iff (G : SimpleGraph (Fin n)) (j k : Fin n) :
    (j = k ∨ (j < k ∧ G.filledGraph.Adj j k)) ↔
      (j = k ∨ ∃ i, i < k ∧ G.Adj i k ∧ Relation.ReflTransGen G.IsEtreeParent i j ∧
        Relation.ReflTransGen G.IsEtreeParent j k) := by
  refine or_congr_right' fun hne ↦ ⟨fun ⟨hjk, h⟩ ↦ ?_, fun ⟨i, _, hik, hij, hjk⟩ ↦ ?_⟩
  · obtain ⟨i, hik, hij⟩ := exists_adj_reflTransGen_isEtreeParent_of_filledGraph_adj h
    exact ⟨i, (le_of_reflTransGen_isEtreeParent hij).trans_lt hjk, hik, hij,
      (transGen_isEtreeParent_of_adj G hjk h).to_reflTransGen⟩
  · have hlt : j < k := (le_of_reflTransGen_isEtreeParent hjk).lt_of_ne hne
    exact ⟨hlt, filledGraph_adj_of_reflTransGen_isEtreeParent (G.le_filledGraph hik) hij hlt⟩

end SimpleGraph
