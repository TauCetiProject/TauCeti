/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Basic

import Mathlib.Order.Disjointed
import TauCeti.Data.Fin.Basic

/-!
# Vertex and edge coverage for ear decompositions

This file proves that an ear decomposition covers the actual vertices and edges of its final
multigraph and that the new parts introduced by distinct ears are disjoint. It packages edge
coverage and disjointness as an equivalence that retains the unique ear index of every
non-initial edge.

This is the edge-partition form of the coverage property in R. Diestel, *Graph Theory*, 6th ed.,
Graduate Texts in Mathematics 173, Springer, 2025, Section 3.1.
-/

public section

open Set

universe u v

namespace Graph.EarDecomposition

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-! ### Vertex and edge coverage -/

private theorem set_graphAfter_eq_union_biUnion {γ : Type*} (d : G.EarDecomposition H)
    (f : Graph α β → Set γ)
    (c : ∀ {K : Graph α β}, G.Ear K → Set γ)
    (hadd : ∀ {K : Graph α β} (e : G.Ear K), f e.add = f K ∪ c e)
    (i : Fin (d.length + 1)) :
    f (d.graphAfter i) =
      f d.initial ∪ ⋃ (j : Fin d.length) (_ : j.castSucc < i), c (d.earAt j).2 := by
  induction i using Fin.induction with
  | zero =>
      simp
  | succ k ih =>
      rw [d.graphAfter_succ, hadd, congrArg f (d.earAt_fst k), ih]
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((hx | ⟨j, hj, hxj⟩) | hxk)
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj.trans k.castSucc_lt_succ, hxj⟩
        · exact Or.inr ⟨k, k.castSucc_lt_succ, hxk⟩
      · rintro (hx | ⟨j, hj, hxj⟩)
        · exact Or.inl (Or.inl hx)
        · have hjk : j ≤ k := not_lt.mp fun hkj ↦ hj.not_ge (Fin.succ_le_castSucc_iff.mpr hkj)
          rcases lt_or_eq_of_le hjk with hjk | rfl
          · exact Or.inl (Or.inr ⟨j, Fin.castSucc_lt_castSucc_iff.mpr hjk, hxj⟩)
          · exact Or.inr hxj

/-- The actual vertices of the `i`-th stage graph are those of the initial graph together with
those traced by the preceding ears. -/
theorem vertexSet_graphAfter_eq_union_biUnion (d : G.EarDecomposition H)
    (i : Fin (d.length + 1)) :
    V(d.graphAfter i) =
      V(d.initial) ∪ ⋃ (j : Fin d.length) (_ : j.castSucc < i), V((d.earAt j).2.toGraph) :=
  d.set_graphAfter_eq_union_biUnion vertexSet (fun e ↦ V(e.toGraph))
    (fun e ↦ e.vertexSet_add) i

/-- An ear decomposition covers every actual vertex of its final graph by its initial graph and
displayed ears. -/
theorem vertexSet_eq_union_iUnion (d : G.EarDecomposition H) :
    V(H) = V(d.initial) ∪ ⋃ j : Fin d.length, V((d.earAt j).2.toGraph) := by
  rw [← congrArg vertexSet d.graphAfter_last, d.vertexSet_graphAfter_eq_union_biUnion]
  simp [Fin.castSucc_lt_last]

/-- The actual edges of the `i`-th stage graph are those of the initial graph together with those
traced by the preceding ears. -/
theorem edgeSet_graphAfter_eq_union_biUnion (d : G.EarDecomposition H)
    (i : Fin (d.length + 1)) :
    E(d.graphAfter i) =
      E(d.initial) ∪ ⋃ (j : Fin d.length) (_ : j.castSucc < i), E((d.earAt j).2.toGraph) :=
  d.set_graphAfter_eq_union_biUnion edgeSet (fun e ↦ E(e.toGraph))
    (fun e ↦ e.edgeSet_add) i

/-- An ear decomposition covers every actual edge of its final graph by its initial graph and
displayed ears. -/
theorem edgeSet_eq_union_iUnion (d : G.EarDecomposition H) :
    E(H) = E(d.initial) ∪ ⋃ j : Fin d.length, E((d.earAt j).2.toGraph) := by
  rw [← congrArg edgeSet d.graphAfter_last, d.edgeSet_graphAfter_eq_union_biUnion]
  simp [Fin.castSucc_lt_last]

/-- In a vertex-started ear decomposition, the displayed ears cover every actual edge of the final
graph. -/
theorem edgeSet_eq_iUnion_of_isVertexStart {d : G.EarDecomposition H} (h : d.IsVertexStart) :
    E(H) = ⋃ j : Fin d.length, E((d.earAt j).2.toGraph) := by
  obtain ⟨v, hv⟩ := d.isVertexStart_iff.mp h
  rw [d.edgeSet_eq_union_iUnion, hv]
  simp

/-- Every ear of a decomposition is edge-disjoint from the initial graph. -/
theorem disjoint_edgeSet_initial_earAt (d : G.EarDecomposition H) (i : Fin d.length) :
    Disjoint E(d.initial) E((d.earAt i).2.toGraph) :=
  ((d.earAt i).2.disjoint_edgeSet_toGraph).mono_left
    (((d.initial_le_graphAfter i.castSucc).trans_eq (d.earAt_fst i).symm).edgeSet_mono)

/-- Distinct ears of an ear decomposition have disjoint edge sets. -/
theorem pairwise_disjoint_edgeSet_earAt (d : G.EarDecomposition H) :
    Pairwise fun i j : Fin d.length ↦
      Disjoint E((d.earAt i).2.toGraph) E((d.earAt j).2.toGraph) := by
  have hlt : ∀ {i j : Fin d.length}, i < j →
      Disjoint E((d.earAt i).2.toGraph) E((d.earAt j).2.toGraph) := by
    intro i j hij
    have hle : (d.earAt i).2.toGraph ≤ (d.earAt j).1 := by
      rw [d.earAt_fst j]
      exact (d.toGraph_earAt_le_graphAfter_succ i).trans
        (d.monotone_graphAfter (Fin.succ_le_castSucc_iff.mpr hij))
    exact (d.earAt j).2.disjoint_edgeSet_toGraph.mono_left hle.edgeSet_mono
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact absurd rfl hij
  · exact (hlt h).symm

/-- The initial vertex set is disjoint from the internal vertices of every displayed ear. -/
theorem disjoint_vertexSet_initial_sdiff_earAt (d : G.EarDecomposition H)
    (i : Fin d.length) :
    Disjoint V(d.initial) (V((d.earAt i).2.toGraph) \ V((d.earAt i).1)) := by
  apply Set.disjoint_sdiff_right.mono_left
  rw [d.earAt_fst i]
  exact (d.initial_le_graphAfter i.castSucc).vertexSet_mono

private theorem vertexSet_sdiff_earAt_eq_disjointed (d : G.EarDecomposition H)
    (i : Fin d.length) :
    V((d.earAt i).2.toGraph) \ V((d.earAt i).1) =
      disjointed (fun j ↦ V(d.graphAfter j)) i.succ := by
  let S : Fin (d.length + 1) → Set α := fun j ↦ V(d.graphAfter j)
  have hS : Monotone S := fun _ _ hij ↦ (d.monotone_graphAfter hij).vertexSet_mono
  rw [← Fin.orderSucc_castSucc i,
    hS.disjointed_succ (not_isMax_of_lt i.castSucc_lt_succ)]
  rw [Fin.orderSucc_castSucc]
  dsimp only [S]
  rw [d.graphAfter_succ, Ear.vertexSet_add, ← d.earAt_fst i, Set.union_sdiff_left]

/-- The internal vertex sets of distinct ears in a decomposition are disjoint. -/
theorem pairwise_disjoint_vertexSet_sdiff_earAt (d : G.EarDecomposition H) :
    Pairwise fun i j : Fin d.length ↦
      Disjoint (V((d.earAt i).2.toGraph) \ V((d.earAt i).1))
        (V((d.earAt j).2.toGraph) \ V((d.earAt j).1)) := by
  let S : Fin (d.length + 1) → Set α := fun i ↦ V(d.graphAfter i)
  intro i j hij
  rw [d.vertexSet_sdiff_earAt_eq_disjointed i, d.vertexSet_sdiff_earAt_eq_disjointed j]
  exact disjoint_disjointed S ((Fin.succ_injective d.length).ne hij)

/-- The vertex set after any prefix is the union of the initial vertex set and the internal
vertices of the preceding ears. -/
theorem vertexSet_graphAfter_eq_union_biUnion_sdiff (d : G.EarDecomposition H)
    (k : Fin (d.length + 1)) :
    V(d.graphAfter k) = V(d.initial) ∪
      ⋃ i : Fin d.length, ⋃ (_ : i.castSucc < k),
        V((d.earAt i).2.toGraph) \ V((d.earAt i).1) :=
  d.set_graphAfter_eq_union_biUnion vertexSet
    (fun {K} e ↦ V(e.toGraph) \ V(K))
    (fun e ↦ by rw [e.vertexSet_add, Set.union_sdiff_self]) k

/-- The final vertex set is the union of the initial vertex set and the internal vertices of the
displayed ears. -/
theorem vertexSet_eq_union_iUnion_sdiff (d : G.EarDecomposition H) :
    V(H) = V(d.initial) ∪
      ⋃ i : Fin d.length, V((d.earAt i).2.toGraph) \ V((d.earAt i).1) := by
  calc
    V(H) = V(d.graphAfter (Fin.last d.length)) := congrArg vertexSet d.graphAfter_last.symm
    _ = _ := by simpa only [Fin.castSucc_lt_last, Set.iUnion_true] using
      d.vertexSet_graphAfter_eq_union_biUnion_sdiff (Fin.last d.length)

/-- Every vertex after any prefix but outside the initial graph is an internal vertex of a unique
preceding ear. -/
theorem existsUnique_castSucc_lt_and_mem_vertexSet_toGraph_sdiff_earAt
    (d : G.EarDecomposition H) (k : Fin (d.length + 1)) {x : α}
    (hx : x ∈ V(d.graphAfter k)) (hx0 : x ∉ V(d.initial)) :
    ∃! i : Fin d.length,
      i.castSucc < k ∧ x ∈ V((d.earAt i).2.toGraph) \ V((d.earAt i).1) := by
  rw [d.vertexSet_graphAfter_eq_union_biUnion_sdiff] at hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hx.resolve_left hx0)
  refine ⟨i, ⟨hi, hxi⟩, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (d.pairwise_disjoint_vertexSet_sdiff_earAt hji) hj.2 hxi

/-- Every vertex of the final graph outside the initial graph is an internal vertex of exactly one
displayed ear. -/
theorem existsUnique_mem_vertexSet_toGraph_sdiff_earAt (d : G.EarDecomposition H) {x : α}
    (hx : x ∈ V(H)) (hx0 : x ∉ V(d.initial)) :
    ∃! i : Fin d.length, x ∈ V((d.earAt i).2.toGraph) \ V((d.earAt i).1) := by
  have hx' : x ∈ V(d.graphAfter (Fin.last d.length)) := by rwa [d.graphAfter_last]
  simpa only [Fin.castSucc_lt_last, true_and] using
    d.existsUnique_castSucc_lt_and_mem_vertexSet_toGraph_sdiff_earAt
      (Fin.last d.length) hx' hx0

/-- In a vertex-started ear decomposition, every actual edge of the final graph is traversed by a
unique displayed ear. -/
theorem existsUnique_mem_edges_walkAt_of_isVertexStart {d : G.EarDecomposition H}
    (h : d.IsVertexStart) {e : β} (he : e ∈ E(H)) :
    ∃! i : Fin d.length, e ∈ (d.walkAt i).2.2.edges := by
  rw [d.edgeSet_eq_iUnion_of_isVertexStart h, mem_iUnion] at he
  obtain ⟨i, hi⟩ := he
  have hmem : ∀ j : Fin d.length, e ∈ (d.walkAt j).2.2.edges ↔ e ∈ E((d.earAt j).2.toGraph) :=
    fun j ↦ by rw [Ear.edgeSet_toGraph, mem_ofPred_eq, d.walkAt_eq j]
  refine ⟨i, (hmem i).mpr hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (d.pairwise_disjoint_edgeSet_earAt hji) ((hmem j).mp hj) hi

/-! ### Indexed edge partition -/

/-- The actual edges of the final graph are partitioned between the initial graph and the
displayed ears, retaining the index of the unique ear containing each non-initial edge. -/
noncomputable def edgeSetEquivInitialSumEarAt (d : G.EarDecomposition H) :
    E(H) ≃ E(d.initial) ⊕ Σ i : Fin d.length, E((d.earAt i).2.toGraph) := by
  classical
  exact (Set.equivOfEq d.edgeSet_eq_union_iUnion).trans <|
    (Equiv.Set.union (Set.disjoint_iUnion_right.mpr d.disjoint_edgeSet_initial_earAt)).trans <|
      Equiv.sumCongr (Equiv.refl _) (Set.unionEqSigmaOfDisjoint d.pairwise_disjoint_edgeSet_earAt)

/-- Forgetting the partition tag after applying the inverse recovers the edge identity. -/
theorem coe_edgeSetEquivInitialSumEarAt_symm_apply (d : G.EarDecomposition H)
    (x : E(d.initial) ⊕ Σ i : Fin d.length, E((d.earAt i).2.toGraph)) :
    ((d.edgeSetEquivInitialSumEarAt.symm x : E(H)) : β) =
      Sum.elim Subtype.val (fun p ↦ p.2.val) x := by
  classical
  cases x <;> simp [edgeSetEquivInitialSumEarAt]

/-- The inverse preserves the identity of an edge tagged as initial. -/
@[simp]
theorem coe_edgeSetEquivInitialSumEarAt_symm_apply_inl (d : G.EarDecomposition H)
    (e : E(d.initial)) :
    ((d.edgeSetEquivInitialSumEarAt.symm (Sum.inl e) : E(H)) : β) = e :=
  d.coe_edgeSetEquivInitialSumEarAt_symm_apply (Sum.inl e)

/-- The inverse preserves the identity of an edge tagged by a displayed ear. -/
@[simp]
theorem coe_edgeSetEquivInitialSumEarAt_symm_apply_inr (d : G.EarDecomposition H)
    (e : Σ i : Fin d.length, E((d.earAt i).2.toGraph)) :
    ((d.edgeSetEquivInitialSumEarAt.symm (Sum.inr e) : E(H)) : β) = e.2 :=
  d.coe_edgeSetEquivInitialSumEarAt_symm_apply (Sum.inr e)

/-- An initial edge is sent to the initial summand of the edge partition. -/
theorem edgeSetEquivInitialSumEarAt_apply_of_mem_initial (d : G.EarDecomposition H)
    {e : E(H)} (he : (e : β) ∈ E(d.initial)) :
    d.edgeSetEquivInitialSumEarAt e = Sum.inl ⟨e, he⟩ := by
  apply d.edgeSetEquivInitialSumEarAt.symm.injective
  apply Subtype.ext
  simp

/-- An edge of a displayed ear is sent to that ear's summand of the edge partition. -/
theorem edgeSetEquivInitialSumEarAt_apply_of_mem_earAt (d : G.EarDecomposition H)
    (i : Fin d.length) {e : E(H)} (he : (e : β) ∈ E((d.earAt i).2.toGraph)) :
    d.edgeSetEquivInitialSumEarAt e = Sum.inr ⟨i, e, he⟩ := by
  apply d.edgeSetEquivInitialSumEarAt.symm.injective
  apply Subtype.ext
  simp

/-- Equality of a partition value with an initial tag is equality of the edge identities. -/
@[simp]
theorem edgeSetEquivInitialSumEarAt_apply_eq_inl_iff (d : G.EarDecomposition H)
    (e : E(H)) (f : E(d.initial)) :
    d.edgeSetEquivInitialSumEarAt e = Sum.inl f ↔ (e : β) = f := by
  constructor
  · intro h
    have h' := congrArg d.edgeSetEquivInitialSumEarAt.symm h
    simpa using congrArg (fun x : E(H) ↦ (x : β)) h'
  · intro h
    apply d.edgeSetEquivInitialSumEarAt.symm.injective
    apply Subtype.ext
    simpa using h

/-- Equality of a partition value with an ear tag is equality of the edge identities. -/
@[simp]
theorem edgeSetEquivInitialSumEarAt_apply_eq_inr_iff (d : G.EarDecomposition H)
    (e : E(H)) (f : Σ i : Fin d.length, E((d.earAt i).2.toGraph)) :
    d.edgeSetEquivInitialSumEarAt e = Sum.inr f ↔ (e : β) = f.2 := by
  constructor
  · intro h
    have h' := congrArg d.edgeSetEquivInitialSumEarAt.symm h
    simpa using congrArg (fun x : E(H) ↦ (x : β)) h'
  · intro h
    apply d.edgeSetEquivInitialSumEarAt.symm.injective
    apply Subtype.ext
    simpa using h

end Graph.EarDecomposition
