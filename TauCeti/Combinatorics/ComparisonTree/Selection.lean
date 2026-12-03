/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparisonTree.Complexity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Comparison complexity of selection

`CompTree.sub_one_le_cost_id_of_solves` gives the lower bound for any fixed rank. It uses
`CompTree.exists_branch_edges` to build the graph of comparisons and
`Fin.exists_perm_apply_lt_of_mem_of_notMem` to change the output rank if the graph is disconnected.
The running-minimum tree `CompTree.scanMin` gives the matching upper bound in
`isComparisonComplexity_min`.

## References

* Jeff Erickson, *Algorithms*, lecture notes, Lecture 12, "Lower Bounds", §12.6
  (revision of Fall 2013).
* Carnegie Mellon University, *Algorithms* (15-451), Fall 2011, Lecture 6, Claims 6.3 and 6.4:
  source of the lower-bound argument, stated for the maximum when `n` is a power of two.
-/

namespace TauCeti
namespace CompTree

/-- A tree solving the fixed-rank problem on all rankings needs at least `n - 1` comparisons
on the identity ranking. -/
public theorem sub_one_le_cost_id_of_solves {n : ℕ} (t : CompTree n (Fin n)) {k : Fin n}
    (ht : t.Solves Set.univ (fun σ a => σ a = k)) :
    n - 1 ≤ t.cost (id : Fin n → Fin n) := by
  classical
  by_contra! hcost
  obtain ⟨E, hE, hEval⟩ := t.exists_branch_edges (γ := Fin n) id
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hG : ¬ G.Connected := by
    intro hc
    have hn := hc.card_vert_le_card_edgeSet_add_one
    have hcard : G.edgeSet.ncard ≤ E.card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (by rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hn
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hcard
    omega
  let a := t.eval (id : Fin n → Fin n)
  have ⟨b, hb⟩ : ∃ b, ¬ G.Reachable a b := by
    by_contra! hreach
    exact hG ((SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr ⟨a, hreach⟩)
  obtain ⟨σ, τ, hlt, horder⟩ := a.exists_perm_apply_lt_of_mem_of_notMem
    (S := {i | G.Reachable a i}) (SimpleGraph.Reachable.refl a) hb
  have hsame i j (hij : s(i, j) ∈ E) : G.Reachable a i ↔ G.Reachable a j := by
    by_cases he : i = j
    · simp [he]
    have hadj : G.Adj i j := (SimpleGraph.fromEdgeSet_adj (s := (E : Set _))).mpr ⟨hij, he⟩
    exact ⟨fun hi => hi.trans hadj.reachable, fun hj => hj.trans hadj.symm.reachable⟩
  have hσ : t.eval ⇑σ = a := hEval σ (fun i j hij => (horder i j (hsame i j hij)).1)
  have hτ : t.eval ⇑τ = a := hEval τ (fun i j hij => (horder i j (hsame i j hij)).2)
  have hkσ : σ a = k := hσ ▸ solves_iff.mp ht σ (Set.mem_univ _)
  have hkτ : τ a = k := hτ ▸ solves_iff.mp ht τ (Set.mem_univ _)
  exact (ne_of_lt hlt) (hkσ.trans hkτ.symm)

/-- Starting with candidate `a`, compare the current smaller item with each item in the list. -/
public def scanMin {n : ℕ} (a : Fin n) : List (Fin n) → CompTree n (Fin n)
  | [] => .leaf a
  | b :: bs => .node a b (scanMin a bs) (scanMin b bs)

/-- With no remaining items, `scanMin` returns the current candidate. -/
@[simp]
public theorem scanMin_nil {n : ℕ} (a : Fin n) : scanMin a [] = .leaf a := by rw [scanMin]

/-- With another item to inspect, `scanMin` compares it with the current candidate. -/
@[simp]
public theorem scanMin_cons {n : ℕ} (a b : Fin n) (bs : List (Fin n)) :
    scanMin a (b :: bs) = .node a b (scanMin a bs) (scanMin b bs) := by
  rw [scanMin]

/-- The depth of `scanMin` is bounded by the number of items still to inspect. -/
public theorem depth_scanMin_le {n : ℕ} (a : Fin n) (bs : List (Fin n)) :
    (scanMin a bs).depth ≤ bs.length := by
  induction bs generalizing a with
  | nil => simp only [scanMin_nil, depth_leaf, List.length_nil, le_refl]
  | cons b bs ih =>
    simp only [scanMin_cons, depth_node, List.length_cons]
    exact Nat.succ_le_succ (max_le (ih a) (ih b))

/-- The index returned by `scanMin` is one of its candidates. -/
public theorem eval_scanMin_mem {n : ℕ} {β : Type*} [LinearOrder β]
    (a : Fin n) (bs : List (Fin n)) (x : Fin n → β) :
    (scanMin a bs).eval x ∈ a :: bs := by
  induction bs generalizing a with
  | nil => simp only [scanMin_nil, eval_leaf, List.mem_singleton]
  | cons b bs ih =>
    simp only [scanMin_cons, eval_node]
    split_ifs
    · exact ((List.sublist_cons_self b bs).cons_cons a).subset (ih a)
    · exact List.mem_cons_of_mem a (ih b)

/-- The value selected by `scanMin` is at most that of any candidate. -/
public theorem eval_scanMin_le {n : ℕ} {β : Type*} [LinearOrder β]
    (a : Fin n) (bs : List (Fin n)) (x : Fin n → β) :
    ∀ b ∈ a :: bs, x ((scanMin a bs).eval x) ≤ x b := by
  induction bs generalizing a with
  | nil => simp only [scanMin_nil, eval_leaf, List.mem_singleton, forall_eq, le_refl]
  | cons b bs ih =>
    intro c hc
    simp only [scanMin_cons, eval_node]
    split_ifs with h
    · rcases List.mem_cons.mp hc with hc | hc
      · exact ih a _ (List.mem_cons.mpr (Or.inl hc))
      rcases List.mem_cons.mp hc with hc | hc
      · subst c
        exact (ih a _ (List.mem_cons_self ..)).trans h.le
      exact ih a _ (List.mem_cons_of_mem _ hc)
    · rcases List.mem_cons.mp hc with hc | hc
      · subst c
        exact (ih b _ (List.mem_cons_self ..)).trans (le_of_not_gt h)
      exact ih b _ hc

end CompTree

/-- Finding the item of rank zero among `n` items takes exactly `n - 1` comparisons in the
worst case, provided there is at least one item. See Erickson, Lecture 12, §12.6 for the
dual formulation of finding the maximum. -/
public theorem isComparisonComplexity_min {n : ℕ} (hn : 0 < n) :
    IsComparisonComplexity (Set.univ : Set (Equiv.Perm (Fin n)))
      (fun σ a => σ a = ⟨0, hn⟩) (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    let bs := (List.finRange n).map Fin.succ
    refine ⟨⟨CompTree.scanMin 0 bs, ?_, ?_⟩, ?_⟩
    · rw [CompTree.solves_iff]
      intro σ _
      apply Fin.le_zero_iff.mp
      have hmem : σ.symm 0 ∈ 0 :: bs := by
        rw [← List.finRange_succ]
        exact List.mem_finRange _
      simpa only [Equiv.apply_symm_apply] using CompTree.eval_scanMin_le 0 bs (⇑σ) _ hmem
    · simpa [bs] using CompTree.depth_scanMin_le 0 bs
    · intro t ht
      exact ⟨Equiv.refl _, Set.mem_univ _, t.sub_one_le_cost_id_of_solves ht⟩

end TauCeti
