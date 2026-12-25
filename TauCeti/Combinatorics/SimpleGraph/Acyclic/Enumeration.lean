/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Decomposition
import TauCeti.Combinatorics.SimpleGraph.Enumeration
import TauCeti.Combinatorics.SimpleGraph.Prufer

/-!
# Counting labelled forests

A forest on a finite vertex set is a tree on the component of a fixed vertex together with a
forest on the remaining vertices. With Cayley's formula for the number of trees, this gives a
recurrence for the number of forests on `n` labelled vertices, whose values for `n = 0, …, 5` are
`1, 1, 2, 7, 38, 291`.

* `TauCeti.natCard_isAcyclic_supp_connectedComponentMk_eq`: the forests in which the component
  of `v` has vertex set `s` are counted by the trees on `s` and the forests on the complement.
* `TauCeti.natCard_isAcyclic_eq_natCard_fin`: the number of forests depends only on the number
  of vertices.
* `TauCeti.natCard_isAcyclic_fin_succ`: the recurrence. It starts from the one forest on no
  vertices (`TauCeti.natCard_isAcyclic_of_subsingleton`).

## References

* The On-Line Encyclopedia of Integer Sequences, A001858 (number of forests of trees on n labeled
  nodes).
-/

public section

namespace TauCeti

open Finset SimpleGraph

variable {V : Type*}

/-- The forests in which the component of `v ∈ s` has vertex set `s` are as many as the pairs of a
tree on `s` and a forest on the complement of `s`. -/
theorem natCard_isAcyclic_supp_connectedComponentMk_eq {s : Set V} {v : V} (hv : v ∈ s) :
    Nat.card {G : SimpleGraph V // G.IsAcyclic ∧ (G.connectedComponentMk v).supp = s} =
      Nat.card {T : SimpleGraph s // T.IsTree} *
        Nat.card {F : SimpleGraph ↥sᶜ // F.IsAcyclic} := by
  -- Splitting off the component of `v` keeps acyclicity, as no edge leaves the component.
  have h (G : {G : SimpleGraph V // (G.connectedComponentMk v).supp = s}) :
      G.val.IsAcyclic ↔ (connectedComponentSuppEquiv hv G).1.val.IsAcyclic ∧
        (connectedComponentSuppEquiv hv G).2.IsAcyclic := by
    rw [connectedComponentSuppEquiv_apply_fst_coe, connectedComponentSuppEquiv_apply_snd]
    refine isAcyclic_iff_induce_and_induce_compl fun x hx y hy hxy ↦ hy ?_
    rw [← G.property] at hx ⊢
    exact ConnectedComponent.mem_supp_of_adj_mem_supp _ hx hxy
  let splitEquiv := (connectedComponentSuppEquiv hv).subtypeEquiv
    (q := fun p ↦ p.1.val.IsAcyclic ∧ p.2.IsAcyclic) h
  let treeEquiv : {G : {G : SimpleGraph s // G.Connected} // G.val.IsAcyclic} ≃
      {T : SimpleGraph s // T.IsTree} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun T ↦ (isTree_iff T).symm)
  rw [← Nat.card_congr treeEquiv, ← Nat.card_prod, ← Nat.card_congr Equiv.subtypeProdEquivProd,
    ← Nat.card_congr splitEquiv, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)]
  simp only [and_comm]

/-- There is one forest on a vertex type with at most one element. -/
@[simp]
theorem natCard_isAcyclic_of_subsingleton [Subsingleton V] :
    Nat.card {G : SimpleGraph V // G.IsAcyclic} = 1 := by
  have : Unique {G : SimpleGraph V // G.IsAcyclic} :=
    { default := ⟨⊥, isAcyclic_bot⟩
      uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

/-- The number of forests on a finite vertex type depends only on the number of vertices. -/
theorem natCard_isAcyclic_eq_natCard_fin (V : Type*) [Finite V] :
    Nat.card {G : SimpleGraph V // G.IsAcyclic} =
      Nat.card {G : SimpleGraph (Fin (Nat.card V)) // G.IsAcyclic} := by
  let e := Finite.equivFin V
  refine Nat.card_congr (e.simpleGraph.subtypeEquiv fun G ↦ ?_)
  rw [Equiv.simpleGraph_apply]
  exact (Iso.comap e.symm G).isAcyclic_iff.symm

/-- **The recurrence for labelled forests.** In a forest on `n + 1` labelled vertices, a given
vertex lies in a tree with `k` further vertices, for some `k ≤ n`. There are `n.choose k` choices
of these vertices and `(k + 1) ^ (k - 1)` trees on them and the given vertex, and the other
`n - k` vertices carry an arbitrary forest. -/
theorem natCard_isAcyclic_fin_succ (n : ℕ) :
    Nat.card {G : SimpleGraph (Fin (n + 1)) // G.IsAcyclic} =
      ∑ k ∈ range (n + 1), n.choose k * ((k + 1) ^ (k - 1) *
        Nat.card {G : SimpleGraph (Fin (n - k)) // G.IsAcyclic}) := by
  have h (s) (hs : s ∈ ((univ : Finset (Fin (n + 1))).erase 0).powerset) :
      Nat.card {G : SimpleGraph (Fin (n + 1)) //
        G.IsAcyclic ∧ (G.connectedComponentMk 0).supp = ↑(insert 0 s)} =
      (#s + 1) ^ (#s - 1) * Nat.card {G : SimpleGraph (Fin (n - #s)) // G.IsAcyclic} := by
    have h0 := notMem_of_mem_powerset_of_notMem hs (notMem_erase 0 _)
    have hv : (0 : Fin (n + 1)) ∈ (↑(insert 0 s) : Set (Fin (n + 1))) :=
      mem_coe.2 (mem_insert_self 0 s)
    have hcard : (↑(insert 0 s) : Set (Fin (n + 1))).ncard = #s + 1 := by
      rw [Set.ncard_coe_finset, card_insert_of_notMem h0]
    have hcompl : (↑(insert 0 s) : Set (Fin (n + 1)))ᶜ.ncard = n - #s := by
      rw [Set.ncard_compl, hcard, Nat.card_fin, Nat.add_sub_add_right]
    have : Nonempty (↑(insert 0 s) : Set (Fin (n + 1))) := ⟨0, hv⟩
    rw [natCard_isAcyclic_supp_connectedComponentMk_eq hv, card_isTree,
      natCard_isAcyclic_eq_natCard_fin, Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard, hcompl,
      Nat.add_sub_add_right]
  rw [card_subtype_eq_sum_powerset _ 0, sum_congr rfl h, sum_powerset_apply_card
    (fun k ↦ (k + 1) ^ (k - 1) * Nat.card {G : SimpleGraph (Fin (n - k)) // G.IsAcyclic})]
  simp

end TauCeti
