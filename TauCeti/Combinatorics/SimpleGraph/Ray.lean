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

/-- **König's infinity lemma** for locally finite simple graphs: if infinitely many vertices are
reachable from `a` in `G`, then there is an infinite simple path (ray) starting at `a`. -/
theorem exists_ray_of_infinite_reachable (G : SimpleGraph V)
    (hlf : ∀ x, {y | G.Adj x y}.Finite) {a : V}
    (hinf : {v | G.Reachable a v}.Infinite) :
    ∃ p : ℕ → V, p 0 = a ∧ Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1)) := by
  let State :=
    {s : V × Set V // s.1 ∉ s.2 ∧ {v | TauCeti.ReachableAvoiding G.AdjHom s.2 s.1 v}.Infinite}
  have h0 : {v | TauCeti.ReachableAvoiding G.AdjHom ∅ a v}.Infinite := hinf.mono fun _ hv =>
    Nonempty.elim hv fun p => reachableAvoiding_adjHom_iff.2 ⟨p, fun u _ => Set.notMem_empty u⟩
  let s0 : State := ⟨(a, ∅), Set.notMem_empty a, h0⟩
  let step : State → State := fun s =>
    let h := exists_adj_infinite_reachableAvoiding (hlf s.val.1) s.property.2
    ⟨(Classical.choose h, insert s.val.1 s.val.2),
      (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  have hstep : ∀ s, G.Adj s.val.1 (step s).val.1 ∧ (step s).val.2 = insert s.val.1 s.val.2 :=
    fun s => ⟨(Classical.choose_spec
      (exists_adj_infinite_reachableAvoiding (hlf s.val.1) s.property.2)).1, rfl⟩
  let seq : ℕ → State := Nat.rec s0 fun _ s => step s
  have hseq : ∀ n, seq (n + 1) = step (seq n) := fun _ => rfl
  have hadj : ∀ n, G.Adj (seq n).val.1 (seq (n + 1)).val.1 := fun n => by
    rw [hseq n]; exact (hstep (seq n)).1
  have hforb : ∀ m n, m < n → (seq m).val.1 ∈ (seq n).val.2 := fun m n hmn => by
    induction n with
    | zero => exact absurd hmn (Nat.not_lt_zero m)
    | succ n ih =>
      rw [hseq n, (hstep (seq n)).2]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with hlt | rfl
      · exact Set.mem_insert_of_mem _ (ih hlt)
      · exact Set.mem_insert _ _
  refine ⟨fun n => (seq n).val.1, rfl, fun m n (hEq : (seq m).val.1 = (seq n).val.1) => ?_, hadj⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd (hEq ▸ hforb m n hlt) (seq n).property.1
  · rfl
  · exact absurd (hEq.symm ▸ hforb n m hgt) (seq m).property.1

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
