/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Infinite simple paths (rays) in locally finite graphs

We prove König's infinity lemma for locally finite simple graphs: if infinitely many vertices are
reachable from a starting vertex `a` in a locally finite simple graph `G`, then there is an
infinite simple path (ray) `p : ℕ → V` starting at `a`.

## Main results

* `SimpleGraph.exists_ray_of_forall_exists_adj`: a ray is constructed greedily if one can always
  step to a new vertex and preserve a property of the visited set and the current vertex.
* `SimpleGraph.exists_ray_of_infinite_reachable`: König's infinity lemma for locally finite simple
  graphs.
* `SimpleGraph.finite_reachable_deleteEdges`: deleting any set of edges crossed by every ray
  starting at `a` leaves only finitely many vertices reachable from `a`.

## References

* D. König, *Theorie der endlichen und unendlichen Graphen*, Akademische Verlagsgesellschaft,
  Leipzig, 1936.
* R. Diestel, *Graph Theory*, 5th edition, Springer, 2017, Proposition 8.2.1.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- One step of König's lemma: if infinitely many vertices are reachable from `x` avoiding `forbid`
and `x` has finitely many neighbors, some neighbor `y ∉ insert x forbid` has infinitely many
vertices reachable from it avoiding `insert x forbid`. -/
private theorem exists_adj_infinite_reachableAvoiding {G : SimpleGraph V}
    {forbid : Set V} {x : V} (hfin : {y | G.Adj x y}.Finite)
    (hinf : {v | TauCeti.ReachableAvoiding G.AdjHom forbid x v}.Infinite) :
    ∃ y, G.Adj x y ∧ y ∉ insert x forbid ∧
      {v | TauCeti.ReachableAvoiding G.AdjHom (insert x forbid) y v}.Infinite := by
  classical
  let nbrs : Set V := {y | G.Adj x y ∧ y ∉ insert x forbid}
  have hsub : {v | TauCeti.ReachableAvoiding G.AdjHom forbid x v} \ {x} ⊆
      ⋃ y ∈ nbrs, {v | TauCeti.ReachableAvoiding G.AdjHom (insert x forbid) y v} := by
    rintro v ⟨hv, hvx⟩
    obtain ⟨p, hp⟩ := reachableAvoiding_adjHom_iff.1 hv
    obtain ⟨q, hq, hqsub⟩ : ∃ q : G.Walk x v, q.IsPath ∧ ∀ u ∈ q.support, u ∈ p.support :=
      ⟨p.bypass, p.bypass_isPath, fun _ hu => p.support_bypass_subset_support hu⟩
    cases q with
    | nil => exact absurd rfl hvx
    | @cons _ y _ hxy r =>
      have hnodup : (x :: r.support).Nodup := hq.support_nodup
      have hxnr : x ∉ r.support := (List.nodup_cons.1 hnodup).1
      have hravoid : ∀ u ∈ r.support, u ∉ insert x forbid := by
        intro u hu
        rintro (rfl | huf)
        · exact hxnr hu
        · exact hp u (hqsub u (List.mem_cons_of_mem x hu)) huf
      exact Set.mem_biUnion ⟨hxy, hravoid y r.start_mem_support⟩
        (reachableAvoiding_adjHom_iff.2 ⟨r, hravoid⟩)
  have hnbrs : nbrs.Finite := hfin.subset fun _ h => h.1
  by_contra hno
  push Not at hno
  exact (hinf.sdiff (Set.finite_singleton x))
    ((hnbrs.biUnion fun y hy => hno y hy.1 hy.2).subset hsub)

/-- **Greedy construction of a ray.** Let `P F v` be a property of a set `F` of forbidden vertices
and a vertex `v`. If `P F v` always gives a neighbour `w` of `v`, different from `v` and not in `F`,
such that `P (insert v F) w` holds, then `P K a` for a vertex `a ∉ K` gives a ray that starts at `a`
and avoids `K`. -/
theorem exists_ray_of_forall_exists_adj {G : SimpleGraph V} {P : Set V → V → Prop}
    (hP : ∀ F v, P F v → ∃ w, G.Adj v w ∧ w ∉ insert v F ∧ P (insert v F) w)
    {K : Set V} {a : V} (ha : a ∉ K) (hK : P K a) :
    ∃ p : ℕ → V, p 0 = a ∧ Function.Injective p ∧ (∀ n, p n ∉ K) ∧
      ∀ n, G.Adj (p n) (p (n + 1)) := by
  choose! next hadj hnew hnext using hP
  -- The state after `n` steps consists of the forbidden set and the current vertex.
  let q : ℕ → Set V × V := Nat.rec (K, a) fun _ x ↦ (insert x.2 x.1, next x.1 x.2)
  have hq (n : ℕ) : P (q n).1 (q n).2 := by
    induction n with
    | zero => exact hK
    | succ n ih => exact hnext _ _ ih
  have hmono : Monotone fun n ↦ (q n).1 := monotone_nat_of_le_succ fun n ↦ Set.subset_insert _ _
  have hnot (n : ℕ) : (q n).2 ∉ (q n).1 := by
    cases n with
    | zero => exact ha
    | succ n => exact hnew _ _ (hq n)
  refine ⟨fun n ↦ (q n).2, rfl, .of_lt_imp_ne fun m n hmn heq ↦ hnot n ?_,
    fun n hn ↦ hnot n (hmono (Nat.zero_le n) hn), fun n ↦ hadj _ _ (hq n)⟩
  exact heq ▸ hmono (Nat.succ_le_of_lt hmn) (Set.mem_insert _ _)

/-- **König's infinity lemma** for locally finite simple graphs: if infinitely many vertices are
reachable from `a` in `G`, then there is an infinite simple path (ray) starting at `a`. -/
theorem exists_ray_of_infinite_reachable (G : SimpleGraph V)
    (hlf : ∀ x, {y | G.Adj x y}.Finite) {a : V}
    (hinf : {v | G.Reachable a v}.Infinite) :
    ∃ p : ℕ → V, p 0 = a ∧ Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1)) := by
  have h0 : {v | TauCeti.ReachableAvoiding G.AdjHom ∅ a v}.Infinite := hinf.mono fun _ hv =>
    Nonempty.elim hv fun p => reachableAvoiding_adjHom_iff.2 ⟨p, fun u _ => Set.notMem_empty u⟩
  obtain ⟨p, hp0, hinj, -, hadj⟩ := exists_ray_of_forall_exists_adj
    (P := fun F v ↦ {u | TauCeti.ReachableAvoiding G.AdjHom F v u}.Infinite)
    (fun _ v ↦ exists_adj_infinite_reachableAvoiding (hlf v)) (Set.notMem_empty a) h0
  exact ⟨p, hp0, hinj, hadj⟩

/-- In a locally finite simple graph `G`, if every ray starting at `a` crosses a set of edges
`cut`, then only finitely many vertices are reachable from `a` after deleting `cut`. -/
theorem finite_reachable_deleteEdges (G : SimpleGraph V)
    (hlf : ∀ x, {y | G.Adj x y}.Finite) {a : V} {cut : Set (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, G.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    {v | (G.deleteEdges cut).Reachable a v}.Finite := by
  by_contra hinf
  have hlf' : ∀ x, {y | (G.deleteEdges cut).Adj x y}.Finite := fun x =>
    (hlf x).subset fun _ h => (SimpleGraph.deleteEdges_adj.1 h).1
  obtain ⟨p, hp0, hpinj, hpadj⟩ :=
    (G.deleteEdges cut).exists_ray_of_infinite_reachable hlf' hinf
  obtain ⟨n, hn⟩ := hcut p hp0 hpinj fun n => (SimpleGraph.deleteEdges_adj.1 (hpadj n)).1
  exact (SimpleGraph.deleteEdges_adj.1 (hpadj n)).2 hn

end SimpleGraph
