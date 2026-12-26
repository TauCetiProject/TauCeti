/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Fine simple graphs

A graph is fine if each edge belongs to only finitely many cycles of each length. We represent
cycles containing an edge by walks beginning with that oriented edge. Fixing the first edge
removes the ambiguity of cyclic permutation and orientation: each unoriented simple cycle
containing the edge has exactly one such representation. In particular, the tail of the cycle
is a walk from the second endpoint back to the first.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012),
  1250016, §2, property (F1) and Definition 2(1).
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph is fine if for each oriented edge and each tail length `n`, there are only
finitely many cycles of length `n + 1` beginning with that edge. -/
def IsFine (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v) (n : ℕ),
    {p : G.Walk v u | p.length = n ∧ (Walk.cons h p).IsCycle}.Finite

/-- Fineness is equivalent to finiteness of the set of cycle tails for each oriented edge
and length. -/
theorem isFine_def : G.IsFine ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v) (n : ℕ),
    {p : G.Walk v u | p.length = n ∧ (Walk.cons h p).IsCycle}.Finite := Iff.rfl

/-- In a fine graph, the set of cycle tails of a given length after an oriented edge is finite. -/
theorem IsFine.finite_cycleTails (hG : G.IsFine) {u v : V} (h : G.Adj u v) (n : ℕ) :
    {p : G.Walk v u | p.length = n ∧ (Walk.cons h p).IsCycle}.Finite := hG h n

/-- Fineness is inherited along any injective graph homomorphism. -/
theorem IsFine.of_copy (hH : H.IsFine) (f : Copy G H) : G.IsFine := by
  intro u v h n
  refine Set.Finite.of_injOn (f := Walk.map f.toHom) ?_
    (Walk.map_injective_of_injective f.injective v u).injOn
    (hH.finite_cycleTails (f.toHom.map_rel h) n)
  intro p hp
  exact ⟨by simpa using hp.1, by simpa using hp.2.map f.injective⟩

/-- A spanning subgraph of a fine graph is fine. -/
theorem IsFine.anti {G' : SimpleGraph V} (hG : G'.IsFine) (h : G ≤ G') : G.IsFine :=
  hG.of_copy (.ofLE _ _ h)

/-- Every subgraph of a fine graph is fine. -/
theorem IsFine.subgraph (hG : G.IsFine) (K : G.Subgraph) : K.coe.IsFine :=
  hG.of_copy K.coeCopy

/-- Isomorphic graphs are fine together. -/
theorem Iso.isFine_iff (f : G ≃g H) : G.IsFine ↔ H.IsFine :=
  ⟨fun h ↦ h.of_copy f.symm.toCopy, fun h ↦ h.of_copy f.toCopy⟩

/-- A graph is fine exactly when each of its connected components is fine.
Every cycle through an edge lifts to the component of its first vertex. -/
theorem isFine_iff_forall_connectedComponent :
    G.IsFine ↔ ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsFine := by
  refine ⟨fun h C ↦ h.of_copy (.induce G C.supp), ?_⟩
  intro h u v huv n
  let C := G.connectedComponentMk u
  have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp rfl huv
  have e : C.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hv⟩ := huv
  refine (((h C).finite_cycleTails e n).image
    (Walk.map (Embedding.induce C.supp).toHom)).subset ?_
  intro p hp
  have hs : ∀ x ∈ p.support, x ∈ C.supp :=
    fun _ hx ↦ ConnectedComponent.sound (Walk.reachable_of_mem_support hx p.end_mem_support)
  refine ⟨p.induce C.supp hs, ⟨?_, ?_⟩, p.map_induce hs⟩
  · exact (Walk.length_induce hs).trans hp.1
  · apply Walk.IsCycle.of_map (f := (Embedding.induce C.supp).toHom)
    change (Walk.cons huv ((p.induce C.supp hs).map (Embedding.induce C.supp).toHom)).IsCycle
    rw [Walk.map_induce]
    exact hp.2

/-- Every acyclic graph is fine, even when its vertices have infinite degree. -/
theorem IsAcyclic.isFine (hG : G.IsAcyclic) : G.IsFine := by
  intro u v h n
  refine Set.finite_empty.subset ?_
  intro p hp
  exact (hG (Walk.cons h p) hp.2).elim

/-- Every locally finite graph is fine. -/
theorem isFine_of_locallyFinite (G : SimpleGraph V) [LocallyFinite G] : G.IsFine := by
  classical
  intro u v h n
  exact (Set.toFinite {p : G.Walk v u | p.length = n}).subset fun _ hp ↦ hp.1

/-- The complete graph on an infinite vertex type is not fine: each edge lies in infinitely
many triangles. -/
@[simp]
theorem not_isFine_top [Infinite V] : ¬ (⊤ : SimpleGraph V).IsFine := by
  classical
  let u : V := Classical.choice inferInstance
  obtain ⟨v, hv⟩ := exists_ne u
  let G : SimpleGraph V := ⊤
  have huv : G.Adj u v := (top_adj u v).mpr hv.symm
  intro hG
  have hS : (G.commonNeighbors v u).Infinite := by
    simpa only [G, commonNeighbors_top_eq, Set.compl_eq_univ_sdiff] using
      ((Set.finite_singleton u).insert v).infinite_compl
  let _ : Infinite (G.commonNeighbors v u) := hS.to_subtype
  let e := G.walkLengthTwoEquivCommonNeighbors v u
  refine (Set.infinite_of_injective_forall_mem
    (f := fun w ↦ (e.symm w).val) (Subtype.val_injective.comp e.symm.injective) ?_).not_finite
      (hG.finite_cycleTails huv 2)
  intro w
  have hw := (mem_commonNeighbors G).mp w.property
  have hvw : v ≠ (w : V) := (top_adj v w).mp hw.1
  have huw : u ≠ (w : V) := (top_adj u w).mp hw.2
  refine ⟨(e.symm w).property, ?_⟩
  have he : (e.symm w).val = hw.1.toWalk.concat hw.2.symm := by
    simp only [e, walkLengthTwoEquivCommonNeighbors_symm_apply_coe]
  rw [he, Walk.concat_eq_append, Adj.toWalk, Walk.cons_nil_append]
  simp [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def, hv, hvw, huw.symm]

end SimpleGraph
