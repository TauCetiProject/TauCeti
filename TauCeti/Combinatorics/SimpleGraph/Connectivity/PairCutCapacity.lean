/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Data.Sym.Crosses
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Capacities of undirected cuts on unordered pairs

This file defines the capacity of a cut for a function on unordered vertex pairs and its simple
support graph. Diagonal pairs never contribute to a cut and are ignored by the support graph.

## Main definitions

* `TauCeti.pairCutCapacity`: the capacity of a cut for weights on unordered vertex pairs.
* `TauCeti.capacitySupport`: the simple support graph of a pair-capacity function.
* `SimpleGraph.unitCutCapacity`: the number of graph edges crossing a vertex cut.

## Main result

* `TauCeti.isSubmodular_pairCutCapacity`: a pair-capacity function nonnegative off the diagonal
  has a submodular cut function.
* `TauCeti.isSymmSubmodular_pairCutCapacity`: the same cut function is symmetric submodular.
* `SimpleGraph.edgeReachability_le_unitCutCapacity`: the local edge reachability of `s` and `t` is
  at most the number of edges crossing a cut that separates `s` from `t`.
* `SimpleGraph.edgeConnectivity_le_unitCutCapacity`: the edge connectivity is at most the number of
  edges crossing a cut with two nonempty sides.
-/

public section

open Finset

namespace TauCeti

variable {V K : Type*}

open Classical in
/-- The capacity of the undirected cut with source side `S` for weights on unordered vertex
pairs. Each crossing pair is counted once; diagonal pairs never cross. -/
noncomputable def pairCutCapacity [Fintype V] [AddCommMonoid K]
    (c : Sym2 V → K) (S : Finset V) : K :=
  ∑ p : Sym2 V, if p.Crosses (S : Set V) then c p else 0

/-- The zero pair-capacity function assigns zero capacity to every cut. -/
@[simp]
theorem pairCutCapacity_zero [Fintype V] [AddCommMonoid K] :
    pairCutCapacity (0 : Sym2 V → K) = 0 := by
  funext S
  simp [pairCutCapacity]

/-- The defining finite-sum formula for `pairCutCapacity`. -/
theorem pairCutCapacity_def [Fintype V] [AddCommMonoid K]
    (c : Sym2 V → K) (S : Finset V)
    [DecidablePred fun p : Sym2 V ↦ p.Crosses (S : Set V)] :
    pairCutCapacity c S =
      ∑ p : Sym2 V, if p.Crosses (S : Set V) then c p else 0 := by
  classical
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Crosses (S : Set V) <;> simp [hp]

/-- The capacity of the empty cut is zero. -/
@[simp]
theorem pairCutCapacity_empty [Fintype V] [AddCommMonoid K] (c : Sym2 V → K) :
    pairCutCapacity c ∅ = 0 := by
  classical
  rw [pairCutCapacity]
  apply sum_eq_zero
  intro p _
  induction p using Sym2.inductionOn with
  | _ x y => simp

/-- Pair cut capacity is unchanged when the two sides of the cut are exchanged. -/
@[simp]
theorem pairCutCapacity_compl [Fintype V] [DecidableEq V] [AddCommMonoid K]
    (c : Sym2 V → K) (S : Finset V) :
    pairCutCapacity c Sᶜ = pairCutCapacity c S := by
  classical
  simp only [pairCutCapacity, Finset.coe_compl, Sym2.crosses_compl]

/-- The capacity of the universal cut is zero. -/
@[simp]
theorem pairCutCapacity_univ [Fintype V] [AddCommMonoid K] (c : Sym2 V → K) :
    pairCutCapacity c univ = 0 := by
  classical
  rw [← compl_empty, pairCutCapacity_compl, pairCutCapacity_empty]

/-- The cut function of weights nonnegative on pairs of distinct vertices is submodular.
Diagonal weights are unrestricted. Together with `pairCutCapacity_compl`, this makes it a symmetric
submodular set function. -/
theorem isSubmodular_pairCutCapacity [Fintype V] [DecidableEq V] [AddCommMonoid K]
    [Preorder K] [IsOrderedAddMonoid K] (c : Sym2 V → K)
    (hc : ∀ x y, x ≠ y → 0 ≤ c s(x, y)) :
    IsSubmodular (pairCutCapacity c) := by
  classical
  rw [isSubmodular_def]
  intro S T
  simp_rw [pairCutCapacity_def]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  simp only [Finset.coe_union, Finset.coe_inter]
  apply p.ite_crosses_union_add_ite_crosses_inter_le (c p) ?_ S T
  induction p using Sym2.inductionOn with
  | _ x y => exact fun h ↦ add_nonneg (hc x y (by simpa using h)) (hc x y (by simpa using h))

/-- The cut function of weights nonnegative on pairs of distinct vertices is symmetric submodular.
Diagonal weights are unrestricted. -/
theorem isSymmSubmodular_pairCutCapacity [Fintype V] [DecidableEq V] [AddCommMonoid K]
    [Preorder K] [IsOrderedAddMonoid K] (c : Sym2 V → K)
    (hc : ∀ x y, x ≠ y → 0 ≤ c s(x, y)) :
    IsSymmSubmodular (pairCutCapacity c) :=
  ⟨pairCutCapacity_compl c, isSubmodular_pairCutCapacity c hc⟩

/-- Diagonal values do not affect pair cut capacities. -/
theorem pairCutCapacity_eq_of_offDiagonal_eq [Fintype V] [AddCommMonoid K]
    (c d : Sym2 V → K) (h : ∀ x y, x ≠ y → c s(x, y) = d s(x, y)) :
    pairCutCapacity c = pairCutCapacity d := by
  funext S
  classical
  simp only [pairCutCapacity]
  apply sum_congr rfl
  intro p _
  induction p using Sym2.inductionOn with
  | _ x y =>
      split_ifs with hxy
      · exact h x y fun hEq ↦ by subst y; simp at hxy
      · rfl

/-- The sum of the two singleton cut capacities is the capacity of their union plus twice the
capacity of the pair joining them. -/
theorem pairCutCapacity_singleton_add_singleton [Fintype V] [DecidableEq V] [AddCommMonoid K]
    (c : Sym2 V → K) {x y : V} (hxy : x ≠ y) :
    pairCutCapacity c {x} + pairCutCapacity c {y} =
      pairCutCapacity c {x, y} + c s(x, y) + c s(x, y) := by
  classical
  rw [pairCutCapacity_def, pairCutCapacity_def, pairCutCapacity_def, ← Finset.sum_add_distrib]
  calc
    (∑ p, ((if p.Crosses ({x} : Finset V) then c p else 0) +
        if p.Crosses ({y} : Finset V) then c p else 0)) =
        ∑ p, ((if p.Crosses ({x, y} : Finset V) then c p else 0) +
          if p = s(x, y) then c p + c p else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      induction p using Sym2.inductionOn with
      | _ a b =>
        by_cases hax : a = x <;> by_cases hbx : b = x <;>
          by_cases hay : a = y <;> by_cases hby : b = y <;> simp_all
    _ = _ := by
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq']
      simp [add_assoc]

/-- The simple support graph of a pair-capacity function. Diagonal capacities are ignored. -/
def capacitySupport [Zero K] [LT K] (c : Sym2 V → K) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {p | 0 < c p}

@[simp]
theorem capacitySupport_adj [Zero K] [LT K] (c : Sym2 V → K) (x y : V) :
    (capacitySupport c).Adj x y ↔ x ≠ y ∧ 0 < c s(x, y) := by
  rw [capacitySupport, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, and_comm]

/-- Changing only diagonal capacities does not change the support graph. -/
theorem capacitySupport_eq_of_offDiagonal_eq [Zero K] [LT K]
    (c d : Sym2 V → K) (h : ∀ x y, x ≠ y → c s(x, y) = d s(x, y)) :
    capacitySupport c = capacitySupport d := by
  ext x y
  simp only [capacitySupport_adj]
  by_cases hxy : x = y
  · simp [hxy]
  · rw [h x y hxy]

end TauCeti

namespace SimpleGraph

variable {V : Type*}

/-- The unit capacity of a vertex cut in a finite simple graph: the number of graph edges
crossing the cut. -/
noncomputable def unitCutCapacity (G : SimpleGraph V) [Finite G.edgeSet]
    (S : Finset V) : ℕ :=
  (Set.toFinite (G.edgeSet ∩ {e | e.Crosses (S : Set V)})).toFinset.card

/-- Unit cut capacity is the number of actual simple-graph edges crossing the cut. -/
theorem unitCutCapacity_eq_ncard (G : SimpleGraph V) [Finite G.edgeSet] (S : Finset V) :
    G.unitCutCapacity S =
      (G.edgeSet ∩ {e | e.Crosses (S : Set V)}).ncard := by
  rw [unitCutCapacity]
  exact (Set.ncard_eq_toFinset_card _ _).symm

/-- The empty cut has unit capacity zero. -/
@[simp]
theorem unitCutCapacity_empty (G : SimpleGraph V) [Finite G.edgeSet] :
    G.unitCutCapacity ∅ = 0 := by
  rw [unitCutCapacity_eq_ncard, Set.ncard_eq_zero]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro e ⟨-, he⟩
  induction e using Sym2.inductionOn with
  | _ x y => simp at he

/-- A cut has unit capacity zero exactly when no graph edge joins a vertex in the cut to a
vertex outside it. -/
theorem unitCutCapacity_eq_zero_iff (G : SimpleGraph V) [Finite G.edgeSet] (S : Finset V) :
    G.unitCutCapacity S = 0 ↔
      ∀ {x : V}, x ∈ S → ∀ {y : V}, y ∉ S → ¬G.Adj x y := by
  rw [unitCutCapacity_eq_ncard, Set.ncard_eq_zero]
  constructor
  · intro h x hx y hy hxy
    have : s(x, y) ∈ G.edgeSet ∩ {e | e.Crosses (S : Set V)} := by
      exact ⟨G.mem_edgeSet.mpr hxy, by simp [hx, hy]⟩
    rw [h] at this
    exact this
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨heG, heS⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Set.mem_ofPred_eq] at heS
      rw [Sym2.crosses_mk_iff] at heS
      rcases heS with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact h hx hy (G.mem_edgeSet.mp heG)
      · exact h hy hx (G.mem_edgeSet.mp heG).symm

/-- The local edge reachability of `s` and `t` is at most the number of edges crossing a cut that
separates `s` from `t`: deleting these edges leaves no walk from `s` to `t`. -/
theorem edgeReachability_le_unitCutCapacity (G : SimpleGraph V) [Finite G.edgeSet]
    {s t : V} {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.edgeReachability s t ≤ G.unitCutCapacity S := by
  refine G.edgeReachability_le_iff.2 fun n hn ↦ ?_
  by_contra! hlt
  rw [unitCutCapacity_eq_ncard, (Set.toFinite _).cast_ncard_eq] at hlt
  obtain ⟨p⟩ := hn hlt
  obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart (S : Set V) hs ht
  obtain ⟨hadj, hnot⟩ := deleteEdges_adj.1 d.adj
  exact hnot ⟨hadj, Sym2.crosses_mk_iff.2 (.inl ⟨hd, hd'⟩)⟩

/-- The edge connectivity is at most the number of edges crossing a cut with two nonempty
sides. -/
theorem edgeConnectivity_le_unitCutCapacity (G : SimpleGraph V) [Finite G.edgeSet]
    {S : Finset V} (hS : S.Nonempty) (hS' : (S : Set V) ≠ Set.univ) :
    G.edgeConnectivity ≤ G.unitCutCapacity S := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 hS'
  exact (G.edgeConnectivity_le_edgeReachability s t).trans
    (G.edgeReachability_le_unitCutCapacity hs ht)

end SimpleGraph
