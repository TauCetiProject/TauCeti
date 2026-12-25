/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.NatCard
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Decomposition
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.GroupTheory.Perm.Basic

/-!
# Counting labelled graphs

On a finite vertex type of size `n` there are `2 ^ (n.choose 2)` simple graphs, of which
`(n.choose 2).choose m` have `m` edges.
The recurrence for the number of connected labelled graphs of positive order is classical.
The proof fixes a vertex and sums over the size of its component. The component carries
a connected graph and the complementary vertex set carries an arbitrary graph.
The graph on no vertices is not connected.

* `TauCeti.connectedGraphCount` counts connected graphs on `Fin n`.
* `SimpleGraph.card_connected` gives the count on any vertex type in terms of `Nat.card`.
  On an infinite vertex type both natural cardinalities vanish.
* `TauCeti.connectedGraphCount_pos_iff` characterises the orders admitting a connected graph.
* `SimpleGraph.card_ncard_edgeSet_eq` counts the graphs with a given number of edges.
* `SimpleGraph.exists_perm_preimage_edgeSet_eq_of_ncard_eq` relates two graphs with the same
  finite number of edges by a permutation of the pairs of distinct vertices.
* `SimpleGraph.card_simpleGraph_eq_sum_powerset` groups all graphs by the component
  containing a fixed vertex.
* `TauCeti.two_pow_choose_two_eq_sum_connectedGraphCount` groups these terms by
  component size. The resulting `TauCeti.connectedGraphCount_succ` gives the counts
  1, 1, 4, 38, 728 and 26,704 for orders one through six.

## References

* E. N. Gilbert, *Enumeration of labelled graphs*, Canadian Journal of Mathematics 8 (1956),
  405-411.
* The On-Line Encyclopedia of Integer Sequences, A001187 (number of connected labelled graphs
  with n nodes), for the values and an equivalent recurrence.
-/

public section

open Finset

namespace TauCeti

open SimpleGraph

/-- The number of connected simple graphs on `n` labelled vertices. -/
noncomputable def connectedGraphCount (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // G.Connected}

/-- By definition, `connectedGraphCount n` counts the connected graphs on `Fin n`. -/
theorem connectedGraphCount_def (n : ℕ) :
    connectedGraphCount n = Nat.card {G : SimpleGraph (Fin n) // G.Connected} := (rfl)

/-- There is a connected graph on `n` labelled vertices exactly when `n` is positive. -/
@[simp] theorem connectedGraphCount_pos_iff {n : ℕ} : 0 < connectedGraphCount n ↔ 0 < n := by
  rw [connectedGraphCount_def, Nat.card_pos_iff, Fin.pos_iff_nonempty]
  constructor
  · rintro ⟨⟨G, hG⟩, _⟩
    exact hG.nonempty
  · intro h
    exact ⟨⟨⟨completeGraph (Fin n), connected_top⟩⟩, inferInstance⟩

/-- There is no connected graph on the empty vertex type. -/
@[simp] theorem connectedGraphCount_zero : connectedGraphCount 0 = 0 :=
  Nat.eq_zero_of_not_pos (connectedGraphCount_pos_iff.not.mpr (Nat.lt_irrefl 0))

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*}

/-- On a finite set of vertices, a graph with `m` edges is a choice of `m` of the pairs of distinct
vertices. -/
theorem card_ncard_edgeSet_eq [Finite V] (m : ℕ) :
    Nat.card {G : SimpleGraph V // G.edgeSet.ncard = m} = ((Nat.card V).choose 2).choose m := by
  classical
  have := Fintype.ofFinite V
  rw [← Sym2.ncard_diagSet_compl, Set.ncard_eq_toFinset_card', ← card_powersetCard,
    ← Set.ncard_ofPred, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun G _ ↦ G.edgeSet.toFinset) (fun G hG ↦ ?_) (fun G H _ _ h ↦ ?_)
    fun s hs ↦ ?_
  · rw [mem_coe, mem_powersetCard, Set.toFinset_subset_toFinset, ← Set.ncard_eq_toFinset_card']
    exact ⟨G.edgeSet_subset_compl_diagSet, hG⟩
  · exact edgeSet_inj.1 (Set.toFinset_inj.1 h)
  · rw [mem_coe, mem_powersetCard, ← coe_subset, Set.coe_toFinset] at hs
    have hE : (fromEdgeSet (s : Set (Sym2 V))).edgeSet = s :=
      edgeSet_fromEdgeSet_of_forall_not_isDiag fun e he ↦ hs.1 he
    exact ⟨fromEdgeSet s, by rw [Set.mem_ofPred_eq, hE, Set.ncard_coe_finset, hs.2], by simp [hE]⟩

/-- Two graphs with the same finite number of edges are related by a permutation of the pairs of
distinct vertices. The permutation need not come from one of the vertices. -/
theorem exists_perm_preimage_edgeSet_eq_of_ncard_eq {G H : SimpleGraph V} [Finite G.edgeSet]
    [Finite H.edgeSet] (h : G.edgeSet.ncard = H.edgeSet.ncard) :
    ∃ τ : Equiv.Perm (Sym2 V), (∀ e, (τ e).IsDiag ↔ e.IsDiag) ∧
      τ ⁻¹' H.edgeSet = G.edgeSet := by
  obtain ⟨b⟩ : Nonempty (G.edgeSet ≃ H.edgeSet) := Finite.card_eq.1 h
  obtain ⟨τ, hτ, hτb⟩ := exists_perm_apply_eq_of_eq_iff Sym2.IsDiag
    (a := ((↑) : G.edgeSet → Sym2 V)) (b := fun e ↦ (b e : Sym2 V))
    (fun _ _ ↦ by rw [Subtype.coe_inj, Subtype.coe_inj, b.injective.eq_iff])
    fun e ↦ propext <| iff_of_false (G.not_isDiag_of_mem_edgeSet e.property)
      (H.not_isDiag_of_mem_edgeSet (b e).property)
  refine ⟨τ, fun e ↦ iff_of_eq (hτ e), (Set.eq_of_subset_of_ncard_le (fun e he ↦ ?_) ?_
    (H.edgeSet.toFinite.preimage τ.injective.injOn)).symm⟩
  · rw [Set.mem_preimage, hτb ⟨e, he⟩]
    exact (b ⟨e, he⟩).property
  · rw [Set.ncard_def, Set.encard_preimage_of_bijective τ.bijective, ← Set.ncard_def, h]

/-- The natural cardinality of the connected graphs depends only on the natural cardinality
of the vertex type. -/
theorem card_connected :
    Nat.card {G : SimpleGraph V // G.Connected} = connectedGraphCount (Nat.card V) := by
  rcases finite_or_infinite V with hV | hV
  · rw [connectedGraphCount_def]
    let e := Finite.equivFin V
    refine Nat.card_congr (e.simpleGraph.subtypeEquiv fun G ↦ ?_)
    rw [Equiv.simpleGraph_apply]
    exact (Iso.comap e.symm G).connected_iff.symm
  · rw [Nat.card_eq_zero_of_infinite (α := V), connectedGraphCount_zero,
      ← Set.ncard_ofPred]
    exact infinite_setOf_connected.ncard

/-- If the complement of `s` is finite, count the graphs in which the component of
`v ∈ s` has vertex set `s`. For infinite `s` both natural cardinalities vanish. -/
theorem card_subtype_supp_connectedComponentMk_eq {s : Set V} [Finite ↥sᶜ] {v : V} (hv : v ∈ s) :
    Nat.card {G : SimpleGraph V // (G.connectedComponentMk v).supp = s} =
      connectedGraphCount s.ncard * 2 ^ (Nat.card V - s.ncard).choose 2 := by
  rw [Nat.card_congr (connectedComponentSuppEquiv hv), Nat.card_prod, card_connected,
    card_simpleGraph]
  simp only [Nat.card_coe_set_eq]
  rcases s.finite_or_infinite with hs | hs
  · rw [Set.ncard_compl s hs]
  · simp [hs.ncard]

/-- Count all graphs by the vertices other than `v` in the component of `v`. -/
theorem card_simpleGraph_eq_sum_powerset [Fintype V] [DecidableEq V] (v : V) :
    Nat.card (SimpleGraph V) = ∑ s ∈ (univ.erase v).powerset,
      connectedGraphCount (#s + 1) * 2 ^ (Fintype.card V - (#s + 1)).choose 2 := by
  classical
  let f (G : SimpleGraph V) := (G.connectedComponentMk v).supp.toFinset.erase v
  have hf : Set.MapsTo f (univ : Finset (SimpleGraph V)) (univ.erase v).powerset :=
    fun G _ ↦ mem_powerset.mpr (erase_subset_erase v (subset_univ _))
  rw [Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_fiberwise hf]
  refine sum_congr rfl fun s hs ↦ ?_
  have hv := notMem_of_mem_powerset_of_notMem hs (notMem_erase v _)
  have he (G : SimpleGraph V) : f G = s ↔ (G.connectedComponentMk v).supp = ↑(insert v s) := by
    have hm : v ∈ (G.connectedComponentMk v).supp.toFinset := by simp
    dsimp only [f]
    rw [erase_eq_iff_eq_insert hm hv, ← coe_inj, Set.coe_toFinset]
  simp only [he]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_subtype_supp_connectedComponentMk_eq (v := v) (mem_insert_self v s)]
  rw [Set.ncard_coe_finset, card_insert_of_notMem hv, Nat.card_eq_fintype_card]

end SimpleGraph

namespace TauCeti

open SimpleGraph

/-- For `n > 0`, the `2 ^ n.choose 2` graphs on `n` labelled vertices are counted by the
size `k` of the component of a given vertex. -/
theorem two_pow_choose_two_eq_sum_connectedGraphCount {n : ℕ} (hn : 0 < n) :
    2 ^ n.choose 2 = ∑ k ∈ Icc 1 n,
      (n - 1).choose (k - 1) * connectedGraphCount k * 2 ^ (n - k).choose 2 := by
  have h := card_simpleGraph_eq_sum_powerset (⟨0, hn⟩ : Fin n)
  rw [card_simpleGraph, Nat.card_fin, Fintype.card_fin,
    sum_powerset_apply_card (fun k ↦ connectedGraphCount (k + 1) * 2 ^ (n - (k + 1)).choose 2)] at h
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.sub_add_cancel hn] at h
  rw [sum_Icc_one_eq_sum_range]
  simpa only [Nat.add_sub_cancel, smul_eq_mul, mul_assoc] using h

/-- The number of connected graphs on `n + 1` labelled vertices is the number of all graphs
minus a weighted sum of the connected counts of orders `1` to `n`. -/
theorem connectedGraphCount_succ (n : ℕ) :
    connectedGraphCount (n + 1) = 2 ^ (n + 1).choose 2 -
      ∑ k ∈ range n, n.choose k * connectedGraphCount (k + 1) * 2 ^ (n - k).choose 2 := by
  rw [two_pow_choose_two_eq_sum_connectedGraphCount (Nat.succ_pos n),
    sum_Icc_one_eq_sum_range, sum_range_succ]
  simp

/-- There is one connected graph on one vertex. -/
@[simp] theorem connectedGraphCount_one : connectedGraphCount 1 = 1 := by
  rw [connectedGraphCount_succ 0]
  simp

/-- There is one connected graph on two labelled vertices. -/
@[simp] theorem connectedGraphCount_two : connectedGraphCount 2 = 1 := by
  rw [connectedGraphCount_succ 1]
  simp [Nat.choose]

/-- There are four connected graphs on three labelled vertices. -/
@[simp] theorem connectedGraphCount_three : connectedGraphCount 3 = 4 := by
  rw [connectedGraphCount_succ 2]
  simp [sum_range_succ, Nat.choose]

/-- There are 38 connected graphs on four labelled vertices. -/
@[simp] theorem connectedGraphCount_four : connectedGraphCount 4 = 38 := by
  rw [connectedGraphCount_succ 3]
  simp [sum_range_succ, Nat.choose]

/-- There are 728 connected graphs on five labelled vertices. -/
@[simp] theorem connectedGraphCount_five : connectedGraphCount 5 = 728 := by
  rw [connectedGraphCount_succ 4]
  simp [sum_range_succ, Nat.choose]

/-- There are 26,704 connected graphs on six labelled vertices. -/
@[simp] theorem connectedGraphCount_six : connectedGraphCount 6 = 26704 := by
  rw [connectedGraphCount_succ 5]
  simp [sum_range_succ, Nat.choose]

end TauCeti
