/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import TauCeti.Data.List.Chain

/-!
# Walks without backtracking in a simple graph

A walk in a simple graph backtracks when it traverses a dart and then immediately the reverse
dart. Since consecutive darts of a walk share a vertex, this happens exactly when two consecutive
edges of the walk coincide. A trail (a walk without repeated edges) never backtracks, and in an
acyclic graph the walks without backtracking are exactly the paths.

A closed walk is a non-backtracking cycle when it does not backtrack even across its closing step,
from its last dart back to its first. These are the closed walks counted by the Ihara zeta function
of a graph and by the traces of the powers of its Hashimoto matrix.

## Main definitions

* `SimpleGraph.NonBacktrackingDartAdj`: two darts can be consecutive in a walk that does not
  backtrack.
* `SimpleGraph.Walk.IsNonBacktrackingCycle`: a closed walk none of whose darts is followed by its
  reverse, the last dart being followed by the first.
* `SimpleGraph.Walk.reduce`: right-to-left contraction of consecutive backtracking steps of a walk.

## Main results

* `SimpleGraph.exists_nonBacktrackingDartAdj_iff`: a dart has a non-backtracking successor exactly
  when its end has degree at least `2`.
* `SimpleGraph.Walk.isChain_ne_edges_iff`: no two consecutive edges of a walk coincide exactly
  when no dart of the walk is followed by its reverse.
* `SimpleGraph.Walk.isChain_ne_edges_iff_getVert_ne`: no two consecutive edges of a walk coincide
  exactly when no vertex of the walk equals the vertex two steps further along.
* `SimpleGraph.Walk.IsTrail.isChain_ne_symm_darts`: a trail does not backtrack.
* `SimpleGraph.IsAcyclic.isPath_iff_isChain_darts`: in an acyclic graph a walk is a path exactly
  when it does not backtrack.
* `SimpleGraph.Walk.isNonBacktrackingCycle_iff`: a closed walk is a non-backtracking cycle exactly
  when it does not backtrack and its first dart is not the reverse of its last one.
* `SimpleGraph.Walk.isNonBacktrackingCycle_iff_chain`: equivalently, its darts form a chain as a
  cycle (`Cycle.Chain`).
* `SimpleGraph.Walk.IsCycle.isNonBacktrackingCycle`: every simple cycle is non-backtracking.
* `SimpleGraph.Walk.isChain_ne_edges_reduce`: the backtracking reduction of a walk has no
  consecutive equal edges.
* `SimpleGraph.Walk.reduce_eq_self_of_isChain`: a walk without consecutive equal edges is unchanged
  by `SimpleGraph.Walk.reduce`.

## References

* A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in Advanced
  Mathematics 128, Cambridge University Press, 2011.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- Two darts are *non-backtracking adjacent* when they can be consecutive darts of a walk that
does not backtrack: the first ends where the second starts, and the second is not the reverse of
the first. -/
abbrev NonBacktrackingDartAdj (d d' : G.Dart) : Prop :=
  d.snd = d'.fst ∧ d' ≠ d.symm

/-- Reversing two darts and swapping them preserves non-backtracking adjacency. -/
@[simp]
theorem nonBacktrackingDartAdj_symm_symm {d d' : G.Dart} :
    G.NonBacktrackingDartAdj d'.symm d.symm ↔ G.NonBacktrackingDartAdj d d' := by
  simp only [NonBacktrackingDartAdj, Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap,
    Dart.symm_symm]
  exact and_congr eq_comm ne_comm

/-- The reversal of a dart `d'` can be followed to the reversal of a dart `d` by non-backtracking
steps exactly when `d` can be followed to `d'`. -/
@[simp]
theorem reflTransGen_nonBacktrackingDartAdj_symm_symm {d d' : G.Dart} :
    Relation.ReflTransGen G.NonBacktrackingDartAdj d'.symm d.symm ↔
      Relation.ReflTransGen G.NonBacktrackingDartAdj d d' := by
  have key {d d' : G.Dart} (h : Relation.ReflTransGen G.NonBacktrackingDartAdj d d') :
      Relation.ReflTransGen G.NonBacktrackingDartAdj d'.symm d.symm :=
    (Relation.reflTransGen_swap.mpr h).lift Dart.symm fun _ _ hd =>
      nonBacktrackingDartAdj_symm_symm.mpr hd
  exact ⟨fun h => by simpa only [Dart.symm_symm] using key h, key⟩

/-- A dart `c` follows a dart `d` without backtracking exactly when it starts where `d` ends and
does not end where `d` starts. -/
theorem nonBacktrackingDartAdj_iff {d c : G.Dart} :
    G.NonBacktrackingDartAdj d c ↔ d.snd = c.fst ∧ c.snd ≠ d.fst := by
  refine and_congr_right fun h => not_congr ⟨fun hc => by simp [hc], fun hc => Dart.ext _ _ ?_⟩
  simp [Prod.ext_iff, ← h, hc]

/-- The dart from the end of a dart `d` to a neighbour `z` other than the start of `d` follows `d`
without backtracking. -/
theorem nonBacktrackingDartAdj_mk {d : G.Dart} {z : V} (h : G.Adj d.snd z) (hz : z ≠ d.fst) :
    G.NonBacktrackingDartAdj d ⟨(d.snd, z), h⟩ :=
  nonBacktrackingDartAdj_iff.mpr ⟨rfl, hz⟩

/-- A dart has a non-backtracking successor exactly when its end has degree at least `2`. -/
theorem exists_nonBacktrackingDartAdj_iff {d : G.Dart} [Fintype (G.neighborSet d.snd)] :
    (∃ c, G.NonBacktrackingDartAdj d c) ↔ 2 ≤ G.degree d.snd := by
  rw [← card_neighborFinset_eq_degree]
  constructor
  · rintro ⟨c, hdc⟩
    obtain ⟨hdc, hc⟩ := nonBacktrackingDartAdj_iff.mp hdc
    exact Finset.one_lt_card.mpr ⟨d.fst, by simpa using d.adj.symm, c.snd, by simp [hdc],
      fun h => hc h.symm⟩
  · intro h
    obtain ⟨z, hz, hzd⟩ := Finset.exists_mem_ne h d.fst
    exact ⟨_, nonBacktrackingDartAdj_mk ((mem_neighborFinset _ _ _).mp hz) hzd⟩

namespace Walk

/-- A nonempty walk and any walk with the same darts have the same starting vertex. -/
theorem start_eq_of_darts_eq {u v u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (hp : ¬p.Nil) (h : p.darts = q.darts) : u = u' := by
  cases p with
  | nil => exact (hp nil_nil).elim
  | cons h₁ p =>
    cases q with
    | nil => simp at h
    | cons h₂ q =>
      simp only [darts_cons, List.cons.injEq] at h
      exact congrArg (fun d => d.toProd.1) h.1

/-- No two consecutive edges of a walk coincide exactly when no dart of the walk is followed by
its reverse. -/
theorem isChain_ne_edges_iff {u v : V} (p : G.Walk u v) :
    p.edges.IsChain (· ≠ ·) ↔ p.darts.IsChain fun d d' => d' ≠ d.symm := by
  induction p with
  | nil => simp
  | cons h p ih =>
    cases p with
    | nil => simp
    | cons h' q =>
      simp only [edges_cons, darts_cons, List.isChain_cons_cons] at ih ⊢
      exact and_congr (DartAdj.edge_ne_iff (d := ⟨(_, _), h⟩) (d' := ⟨(_, _), h'⟩) rfl) ih

/-- A trail does not backtrack: none of its darts is followed by its reverse. -/
theorem IsTrail.isChain_ne_symm_darts {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    p.darts.IsChain fun d d' => d' ≠ d.symm :=
  p.isChain_ne_edges_iff.mp hp.edges_nodup.isChain

/-- No two consecutive edges of a walk coincide exactly when no vertex of the walk equals the
vertex two steps further along. -/
theorem isChain_ne_edges_iff_getVert_ne {u v : V} (p : G.Walk u v) :
    p.edges.IsChain (· ≠ ·) ↔ ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    cases p with
    | nil => simp
    | cons h' q =>
      rw [edges_cons, edges_cons, List.isChain_cons_cons, ← edges_cons h' q, ih]
      refine ⟨fun ⟨hne, hq⟩ i hi => ?_, fun H => ⟨?_, fun i hi => H (i + 1) ?_⟩⟩
      · rcases i with _ | i
        · exact fun he => hne (Sym2.eq_iff.2 (.inr ⟨he.trans q.getVert_zero, rfl⟩))
        · exact hq i (by simp only [length_cons] at hi ⊢; omega)
      · have := H 0 (by simp)
        simp only [getVert_zero, getVert_cons_succ, ne_eq] at this
        simp [h.ne, this]
      · simp only [length_cons] at hi ⊢
        omega

/-- A closed walk is a *non-backtracking cycle* when none of its darts is followed by its reverse,
including across the closing step: no dart of `p.darts ++ p.darts.take 1` is followed by its
reverse. In Terras's terms it is a closed path without backtracking and without tail. The walk of
length zero is one vacuously. -/
def IsNonBacktrackingCycle {u : V} (p : G.Walk u u) : Prop :=
  (p.darts ++ p.darts.take 1).IsChain fun d d' => d' ≠ d.symm

@[simp]
theorem isNonBacktrackingCycle_nil {u : V} : (nil : G.Walk u u).IsNonBacktrackingCycle := by
  simp [IsNonBacktrackingCycle]

/-- A closed walk is a non-backtracking cycle exactly when it does not backtrack and, unless it is
the walk of length zero, its first dart is not the reverse of its last one (it has no tail). -/
theorem isNonBacktrackingCycle_iff {u : V} (p : G.Walk u u) :
    p.IsNonBacktrackingCycle ↔ p.darts.IsChain (fun d d' => d' ≠ d.symm) ∧
      ∀ hp : ¬p.Nil, p.firstDart hp ≠ (p.lastDart hp).symm := by
  rw [IsNonBacktrackingCycle, List.isChain_append_take_one_iff]
  simp

/-- A closed walk is a non-backtracking cycle exactly when its darts form a chain as a cycle for
the relation of not being followed by the reverse. -/
theorem isNonBacktrackingCycle_iff_chain {u : V} (p : G.Walk u u) :
    p.IsNonBacktrackingCycle ↔ Cycle.Chain (fun d d' => d' ≠ d.symm) (p.darts : Cycle G.Dart) := by
  rw [IsNonBacktrackingCycle]
  cases p.darts with
  | nil => simp
  | cons d l => simp [Cycle.chain_coe_cons]

/-- A closed walk is a non-backtracking cycle exactly when its darts, followed by its first dart
again, form a chain of non-backtracking adjacent darts. -/
theorem isNonBacktrackingCycle_iff_isChain {u : V} (p : G.Walk u u) :
    p.IsNonBacktrackingCycle ↔
      (p.darts ++ p.darts.take 1).IsChain G.NonBacktrackingDartAdj := by
  refine ⟨fun h => ?_, fun h => h.imp fun _ _ h => h.2⟩
  have hadj : (p.darts ++ p.darts.take 1).IsChain G.DartAdj :=
    List.isChain_append_take_one_iff.mpr ⟨p.isChain_dartAdj_darts, fun _ => by simp [DartAdj]⟩
  rw [IsNonBacktrackingCycle, List.isChain_iff_forall_rel_of_append_cons_cons] at h
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hadj ⊢
  exact fun _ _ _ _ hl => ⟨hadj hl, h hl⟩

/-- A simple cycle does not backtrack, including at the closing step. -/
theorem IsCycle.isNonBacktrackingCycle {u : V} {p : G.Walk u u} (h : p.IsCycle) :
    p.IsNonBacktrackingCycle := by
  refine p.isNonBacktrackingCycle_iff.mpr ⟨h.isTrail.isChain_ne_symm_darts, fun hp he => ?_⟩
  exact h.snd_ne_penultimate (by simpa using congrArg (fun d => d.toProd.2) he)

/-- Contract consecutive backtracking steps of a walk from the right: prepending `h : G.Adj u w`
to `p` cancels the leading step `h' : G.Adj w x` of `p.reduce` when `u = x`, and prepends `h`
otherwise. -/
def reduce [DecidableEq V] {u v : V} : G.Walk u v → G.Walk u v
  | nil => nil
  | cons h p =>
    match reduce p with
    | nil => cons h nil
    | cons (v := x) h' q =>
      if hux : u = x then q.copy hux.symm rfl else cons h (cons h' q)

/-- Reducing the empty walk yields the empty walk. -/
@[simp]
theorem reduce_nil [DecidableEq V] {u : V} : (nil : G.Walk u u).reduce = nil := (rfl)

/-- Unfold `SimpleGraph.Walk.reduce` on `cons h p` in terms of `p.reduce`. -/
theorem reduce_cons [DecidableEq V] {u w v : V} (h : G.Adj u w) (p : G.Walk w v) :
    (cons h p).reduce =
      match p.reduce with
      | nil => cons h nil
      | cons (v := x) h' q =>
        if hux : u = x then q.copy hux.symm rfl else cons h (cons h' q) := (rfl)

/-- The backtracking reduction of any walk has no two consecutive equal edges. -/
theorem isChain_ne_edges_reduce [DecidableEq V] {u v : V} (p : G.Walk u v) :
    p.reduce.edges.IsChain (· ≠ ·) := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [reduce_cons]
    rcases hp : p.reduce with _ | @⟨_, x, _, h', q⟩
    · simp
    · rw [hp] at ih
      dsimp only
      split_ifs with hux
      · simpa using ih.tail
      · rw [edges_cons, edges_cons, List.isChain_cons_cons]
        refine ⟨fun heq => hux ?_, by simpa only [edges_cons] using ih⟩
        rcases Sym2.eq_iff.1 heq with ⟨huw, _⟩ | ⟨hux', _⟩
        · exact (h.ne huw).elim
        · exact hux'

/-- Every vertex visited by `p.reduce` was visited by `p`. -/
theorem support_reduce_subset [DecidableEq V] {u v : V} (p : G.Walk u v) :
    p.reduce.support ⊆ p.support := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [reduce_cons]
    rcases hp : p.reduce with _ | @⟨_, x, _, h', q⟩
    · intro z hz
      simp only [support_cons, support_nil, List.mem_cons] at hz ⊢
      rcases hz with rfl | rfl | hz
      · exact Or.inl rfl
      · exact Or.inr p.end_mem_support
      · cases hz
    · rw [hp] at ih
      dsimp only
      split_ifs with hux
      · intro z hz
        rw [support_copy] at hz
        exact List.mem_cons_of_mem _ (ih (List.mem_cons_of_mem _ hz))
      · intro z hz
        rw [support_cons, List.mem_cons] at hz ⊢
        exact hz.imp_right fun hzr => ih hzr

/-- Reducing backtracking never increases the length of a walk. -/
theorem length_reduce_le [DecidableEq V] {u v : V} (p : G.Walk u v) :
    p.reduce.length ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [reduce_cons]
    rcases hp : p.reduce with _ | @⟨_, x, _, h', q⟩
    · simp
    · rw [hp] at ih
      dsimp only
      split_ifs with hux <;> simp only [length_copy, length_cons] at ih ⊢ <;> omega

/-- A walk without consecutive equal edges is unchanged by `SimpleGraph.Walk.reduce`. -/
theorem reduce_eq_self_of_isChain [DecidableEq V] {u v : V} {p : G.Walk u v}
    (hp : p.edges.IsChain (· ≠ ·)) : p.reduce = p := by
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
    cases p with
    | nil => rfl
    | @cons _ x _ h' q =>
      rw [edges_cons, edges_cons, List.isChain_cons_cons] at hp
      have ihq : (cons h' q).reduce = cons h' q := ih (by simpa only [edges_cons] using hp.2)
      rw [reduce_cons, ihq]
      dsimp only
      have hux : u ≠ x := fun hux => hp.1 (by subst hux; exact Sym2.eq_swap)
      simp [hux]

/-- `SimpleGraph.Walk.reduce` is idempotent. -/
@[simp]
theorem reduce_reduce [DecidableEq V] {u v : V} (p : G.Walk u v) :
    p.reduce.reduce = p.reduce :=
  reduce_eq_self_of_isChain p.isChain_ne_edges_reduce

end Walk

/-- In an acyclic graph, a walk is a path exactly when none of its darts is followed by its
reverse. -/
theorem IsAcyclic.isPath_iff_isChain_darts (hG : G.IsAcyclic) {u v : V} (p : G.Walk u v) :
    p.IsPath ↔ p.darts.IsChain fun d d' => d' ≠ d.symm :=
  (hG.isPath_iff_isChain p).trans p.isChain_ne_edges_iff

end SimpleGraph
