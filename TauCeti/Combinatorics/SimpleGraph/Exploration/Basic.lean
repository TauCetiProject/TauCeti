/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Exploring a finite graph one vertex at a time

This file defines the exploration of a simple graph `G` on a finite linearly ordered vertex
type `V`, the procedure through which the component sizes of random graphs are analysed. The
exploration keeps a set of processed vertices and a set of discovered vertices waiting to be
processed. At each step the least waiting vertex, or the least unprocessed vertex when none is
waiting, becomes current; its unseen neighbours are discovered and join the waiting vertices,
and it is processed. After `Fintype.card V` steps every vertex is processed and the
exploration stops.

The exploration walk starts at `0` and moves at each step by the number of discoveries minus
one. Nothing is waiting exactly at the initial time and at the strict descending records of
the walk, which are therefore the times at which the exploration restarts in a new component
(and the final time). The height of the walk above its running minimum counts the waiting
vertices other than the current one: these are the vertices to which an edge from the current
vertex would be an extra edge of its component.

The steps of an exploration only read the adjacency between unprocessed vertices. This is the
locality behind the analysis of the components of random graphs: from a given state, the
future of the exploration is independent of the edges at the processed vertices.

## Main definitions

* `TauCeti.ExplorationState`: the processed and the waiting vertices.
* `TauCeti.ExplorationState.current`, `TauCeti.ExplorationState.unseen`,
  `TauCeti.ExplorationState.slots`, `TauCeti.ExplorationState.discoveries`: the current vertex,
  the untouched vertices, the number of other waiting vertices, and the discovered neighbours.
* `TauCeti.ExplorationState.step`: one step of the exploration of a graph.
* `SimpleGraph.explorationState`: the state of the exploration of `G` after `k` steps.
* `SimpleGraph.explorationWalk`: the exploration walk of `G`.
* `SimpleGraph.IsExplorationBoundary`: the initial time or a strict descending record of the
  exploration walk.

## Main results

* `SimpleGraph.card_processed_explorationState`: up to the final step, `k` vertices are processed
  after `k` steps.
* `SimpleGraph.mem_processed_union_waiting_explorationState_of_adj`: the neighbours of a processed
  vertex are processed or waiting.
* `SimpleGraph.existsUnique_current_explorationState_eq_singleton`: every vertex is current at
  exactly one step.
* `SimpleGraph.explorationState_of_le`: the exploration is constant after `Fintype.card V`
  steps, when every vertex is processed.
* `SimpleGraph.waiting_explorationState_eq_empty_iff`: up to the final step, nothing is waiting
  exactly at the boundaries.
* `SimpleGraph.slots_explorationState`: the number of other waiting vertices is the height of the
  exploration walk above its running minimum.
* `SimpleGraph.explorationWalk_succ_of_isExplorationBoundary`: at a boundary the walk lies exactly
  one below its previous minimum.
* `SimpleGraph.card_unseen_explorationState`: the count of the unseen vertices.
* `SimpleGraph.card_unseen_explorationState_eq_of_explorationWalk_eq`: the exploration walk up to
  `k` determines the number of unseen vertices at step `k`.
* `TauCeti.ExplorationState.iterate_step_eq_of_adj_iff`: two graphs with the same adjacency
  between the vertices not yet processed are explored in the same way.

## Implementation notes

A state is recorded before the next current vertex is chosen, so choosing a new root after a
component is finished takes no extra step. Adjacency is not assumed decidable: the discoveries
are defined classically, as the exploration is applied to random graphs.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752 (2024), §7.1, (7.1).
* D. Aldous, *Brownian excursions, critical random graphs and the multiplicative coalescent*,
  Ann. Probab. 25 (1997), §1.3.
-/

public section

open Finset

namespace TauCeti

/-- A state of the exploration of a graph on `V`: the vertices already processed and the
discovered vertices still waiting to be processed. The state is recorded before the next vertex
to process is chosen. -/
@[ext]
structure ExplorationState (V : Type*) where
  /-- The vertices already processed. -/
  processed : Finset V
  /-- The discovered vertices waiting to be processed. -/
  waiting : Finset V

namespace ExplorationState

variable {V : Type*} [Fintype V] [LinearOrder V] (s : ExplorationState V)

/-- The vertices among which the next vertex to process is chosen: the waiting vertices, or all
unprocessed vertices when none is waiting, so that the exploration restarts. -/
def candidates : Finset V :=
  if s.waiting.Nonempty then s.waiting else s.processedᶜ

/-- The vertex processed next, as a singleton: the least candidate. It is `∅` when there is no
candidate left. -/
def current : Finset V :=
  if h : s.candidates.Nonempty then {s.candidates.min' h} else ∅

/-- The vertices that are neither processed, nor waiting, nor current. -/
def unseen : Finset V :=
  (s.processed ∪ s.waiting ∪ s.current)ᶜ

/-- The number of waiting vertices other than the current one. -/
def slots : ℕ :=
  #(s.waiting \ s.current)

open scoped Classical in
/-- The unseen neighbours in `G` of the current vertex, discovered when it is processed. -/
noncomputable def discoveries (G : SimpleGraph V) : Finset V :=
  s.unseen.filter fun v ↦ ∃ u ∈ s.current, G.Adj u v

/-- One step of the exploration of `G`: the current vertex is processed, and in the waiting set
it is replaced by its discoveries. -/
noncomputable def step (G : SimpleGraph V) : ExplorationState V :=
  ⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ s.discoveries G⟩

variable {s}

theorem slots_def : s.slots = #(s.waiting \ s.current) :=
  (rfl)

/-- When some vertex is waiting, the next vertex is chosen among the waiting ones. -/
theorem candidates_eq_waiting (h : s.waiting.Nonempty) : s.candidates = s.waiting := by
  simp [candidates, h]

/-- When nothing is waiting, the exploration restarts from an unprocessed vertex. -/
theorem candidates_eq_compl_processed (h : s.waiting = ∅) : s.candidates = s.processedᶜ := by
  simp [candidates, h]

/-- The current vertex is the least candidate, when there is one. -/
theorem current_eq_singleton_min' (h : s.candidates.Nonempty) :
    s.current = {s.candidates.min' h} := by
  simp [current, h]

theorem current_subset_candidates : s.current ⊆ s.candidates := by
  unfold current
  split_ifs with h
  · simpa using min'_mem _ h
  · exact empty_subset _

/-- No vertex is current exactly when there is no candidate. -/
theorem current_eq_empty_iff : s.current = ∅ ↔ s.candidates = ∅ := by
  unfold current
  split_ifs with h
  · simp [h.ne_empty]
  · simpa [not_nonempty_iff_eq_empty] using h

/-- At most one vertex is current. -/
theorem card_current_le_one : #s.current ≤ 1 := by
  unfold current
  split_ifs <;> simp

/-- When some vertex is waiting, the current vertex is one of them. -/
theorem current_subset_waiting (h : s.waiting.Nonempty) : s.current ⊆ s.waiting :=
  candidates_eq_waiting h ▸ current_subset_candidates

/-- If no processed vertex is waiting, the current vertex is not processed. -/
theorem disjoint_current_processed (h : Disjoint s.processed s.waiting) :
    Disjoint s.current s.processed := by
  refine disjoint_of_subset_left current_subset_candidates ?_
  unfold candidates
  split_ifs
  · exact h.symm
  · exact sdiff_disjoint

@[simp]
theorem mem_unseen {v : V} :
    v ∈ s.unseen ↔ v ∉ s.processed ∧ v ∉ s.waiting ∧ v ∉ s.current := by
  simp [unseen]

/-- When some vertex is waiting, the unseen vertices are those neither processed nor waiting. -/
theorem unseen_eq_compl_of_waiting_nonempty (h : s.waiting.Nonempty) :
    s.unseen = (s.processed ∪ s.waiting)ᶜ := by
  rw [unseen, union_eq_left.2 ((current_subset_waiting h).trans subset_union_right)]

@[simp]
theorem mem_discoveries {G : SimpleGraph V} {v : V} :
    v ∈ s.discoveries G ↔ v ∈ s.unseen ∧ ∃ u ∈ s.current, G.Adj u v := by
  unfold discoveries
  classical
  exact mem_filter

/-- Only unseen vertices are discovered. -/
theorem discoveries_subset_unseen (G : SimpleGraph V) : s.discoveries G ⊆ s.unseen :=
  fun _ hv ↦ (mem_discoveries.1 hv).1

@[simp]
theorem step_processed (G : SimpleGraph V) : (s.step G).processed = s.processed ∪ s.current :=
  (rfl)

@[simp]
theorem step_waiting (G : SimpleGraph V) :
    (s.step G).waiting = (s.waiting \ s.current) ∪ s.discoveries G :=
  (rfl)

theorem step_def (G : SimpleGraph V) :
    s.step G = ⟨s.processed ∪ s.current, (s.waiting \ s.current) ∪ s.discoveries G⟩ :=
  (rfl)

/-- Two successive states determine the discoveries without querying adjacency again. -/
theorem step_waiting_inter_unseen (s : ExplorationState V) (G : SimpleGraph V) :
    (s.step G).waiting ∩ s.unseen = s.discoveries G := by
  ext v
  simp only [step_waiting, mem_inter, mem_union, mem_sdiff, mem_discoveries, mem_unseen]
  grind

/-- The number of other waiting vertices is one less than the number of waiting vertices, or
zero when none is waiting. -/
theorem slots_eq_card_waiting_sub_one : s.slots = #s.waiting - 1 := by
  rcases s.waiting.eq_empty_or_nonempty with h | h
  · simp [slots, h]
  · rw [slots, card_sdiff_of_subset (current_subset_waiting h),
      current_eq_singleton_min' (candidates_eq_waiting h ▸ h), card_singleton]

/-- The waiting vertices after a step are the other waiting vertices and the discoveries. -/
theorem card_step_waiting (G : SimpleGraph V) :
    #(s.step G).waiting = s.slots + #(s.discoveries G) := by
  refine card_union_of_disjoint (disjoint_left.2 fun v hv hd ↦ ?_)
  exact (mem_unseen.1 (discoveries_subset_unseen G hd)).2.1 (mem_sdiff.1 hv).1

/-- A step uses up at most one waiting vertex, so after `t` steps at least `#s.waiting - t` vertices
are waiting. -/
theorem card_waiting_le_card_waiting_iterate_step_add (G : SimpleGraph V) (t : ℕ) :
    #s.waiting ≤ #((fun s : ExplorationState V ↦ s.step G)^[t] s).waiting + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', card_step_waiting, slots_eq_card_waiting_sub_one]
    omega

/-- A step keeps the processed and the waiting vertices disjoint. -/
theorem disjoint_step (h : Disjoint s.processed s.waiting) (G : SimpleGraph V) :
    Disjoint (s.step G).processed (s.step G).waiting := by
  rw [disjoint_left]
  intro v hv hw
  have hd := s.discoveries_subset_unseen G
  simp only [step_processed, step_waiting, mem_union, mem_sdiff] at hv hw
  rcases hw with ⟨hw, hc⟩ | hw
  · rcases hv with hv | hv
    · exact disjoint_left.1 h hv hw
    · exact hc hv
  · have := mem_unseen.1 (hd hw)
    tauto

/-- A step only adds vertices to the processed and the waiting ones. -/
theorem processed_union_waiting_subset_step (G : SimpleGraph V) :
    s.processed ∪ s.waiting ⊆ (s.step G).processed ∪ (s.step G).waiting := by
  intro v hv
  simp only [step_processed, step_waiting, mem_union, mem_sdiff] at hv ⊢
  rcases hv with hv | hv
  · exact Or.inl (Or.inl hv)
  · by_cases hc : v ∈ s.current
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (Or.inl ⟨hv, hc⟩)

/-- The vertices neither processed nor waiting after a step are the unseen vertices that the step
does not discover. -/
theorem compl_processed_union_waiting_step (G : SimpleGraph V) :
    ((s.step G).processed ∪ (s.step G).waiting)ᶜ = s.unseen \ s.discoveries G := by
  ext v
  simp only [step_processed, step_waiting, mem_compl, mem_union, mem_sdiff, mem_unseen]
  grind

/-- The number of vertices neither processed nor waiting after a step is the number of unseen
vertices before it minus the number of discoveries. -/
theorem card_compl_processed_union_waiting_step (G : SimpleGraph V) :
    #((s.step G).processed ∪ (s.step G).waiting)ᶜ = #s.unseen - #(s.discoveries G) := by
  rw [compl_processed_union_waiting_step, card_sdiff_of_subset (discoveries_subset_unseen G)]

/-- While some vertex is waiting, a step moves the discoveries to the waiting vertices and uses up
the current one, so it lowers the number of vertices not yet processed by one. -/
theorem card_compl_processed_union_waiting_step_add (h : s.waiting.Nonempty) (G : SimpleGraph V) :
    #((s.step G).processed ∪ (s.step G).waiting)ᶜ + #(s.step G).waiting + 1 =
      #(s.processed ∪ s.waiting)ᶜ + #s.waiting := by
  have hd := card_le_card (discoveries_subset_unseen (s := s) G)
  have hw := h.card_pos
  rw [card_compl_processed_union_waiting_step, card_step_waiting, slots_eq_card_waiting_sub_one,
    ← unseen_eq_compl_of_waiting_nonempty h]
  omega

/-- A step only reads the adjacency between vertices that are not processed. -/
theorem step_eq_step_of_adj_iff (h : Disjoint s.processed s.waiting) {G G' : SimpleGraph V}
    (hG : ∀ x ∉ s.processed, ∀ y ∉ s.processed, (G.Adj x y ↔ G'.Adj x y)) :
    s.step G = s.step G' := by
  have hd : s.discoveries G = s.discoveries G' := by
    ext x
    simp only [mem_discoveries]
    refine and_congr_right fun hx ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    exact hG u (disjoint_left.1 (disjoint_current_processed h) hu) x (mem_unseen.1 hx).1
  ext x <;> simp [hd]

/-- Two graphs with the same adjacency between the vertices that are not processed in the state
`s` are explored in the same way from `s`. -/
theorem iterate_step_eq_of_adj_iff (h : Disjoint s.processed s.waiting) {G G' : SimpleGraph V}
    (hG : ∀ x ∉ s.processed, ∀ y ∉ s.processed, (G.Adj x y ↔ G'.Adj x y)) (t : ℕ) :
    (fun s : ExplorationState V ↦ s.step G)^[t] s =
      (fun s : ExplorationState V ↦ s.step G')^[t] s := by
  induction t generalizing s with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_eq_step_of_adj_iff h hG]
    refine ih (disjoint_step h G') fun x hx y hy ↦ hG x (fun h ↦ hx ?_) y (fun h ↦ hy ?_)
    all_goals simp [h]

/-- A step adds the current vertex to the processed ones. -/
theorem card_step_processed (h : Disjoint s.processed s.waiting) (G : SimpleGraph V) :
    #(s.step G).processed = #s.processed + #s.current := by
  rw [step_processed, card_union_of_disjoint (disjoint_current_processed h).symm]

/-- Counting the vertices: the unseen, processed, current and other waiting vertices partition
the vertex set. -/
theorem card_unseen_add (h : Disjoint s.processed s.waiting) :
    #s.unseen + #s.processed + #s.current + s.slots = Fintype.card V := by
  have hc := disjoint_current_processed h
  have hu : s.processed ∪ s.waiting ∪ s.current =
      s.processed ∪ s.current ∪ (s.waiting \ s.current) := by
    ext v
    by_cases hv : v ∈ s.current <;> simp [hv]
  have hd : Disjoint (s.processed ∪ s.current) (s.waiting \ s.current) := by
    rw [Finset.disjoint_union_left]
    exact ⟨h.mono_right sdiff_subset, disjoint_sdiff⟩
  have hcard : #(s.processed ∪ s.waiting ∪ s.current) =
      #s.processed + #s.current + s.slots := by
    rw [hu, card_union_of_disjoint hd, card_union_of_disjoint hc.symm, slots]
  have hle := card_le_univ (s.processed ∪ s.waiting ∪ s.current)
  rw [unseen, card_compl]
  omega

/-- Before every vertex is processed, there is a current vertex. -/
theorem card_current_eq_one (h : #s.processed < Fintype.card V) : #s.current = 1 := by
  have hc : s.candidates.Nonempty := by
    rcases s.waiting.eq_empty_or_nonempty with hw | hw
    · rw [candidates_eq_compl_processed hw, ← card_pos, card_compl]
      omega
    · rwa [candidates_eq_waiting hw]
  rw [current_eq_singleton_min' hc, card_singleton]

omit [LinearOrder V] in
/-- Once every vertex is processed, nothing is waiting. -/
theorem waiting_eq_empty_of_processed_eq_univ (h : Disjoint s.processed s.waiting)
    (hp : s.processed = univ) : s.waiting = ∅ :=
  eq_empty_of_forall_notMem fun v hv ↦ disjoint_left.1 h (hp ▸ mem_univ v) hv

/-- Once every vertex is processed, no vertex is current. -/
theorem current_eq_empty_of_processed_eq_univ (h : Disjoint s.processed s.waiting)
    (hp : s.processed = univ) : s.current = ∅ := by
  rw [current_eq_empty_iff,
    candidates_eq_compl_processed (waiting_eq_empty_of_processed_eq_univ h hp), hp, compl_univ]

/-- A step without a current vertex changes nothing. -/
theorem step_of_current_eq_empty (h : s.current = ∅) (G : SimpleGraph V) : s.step G = s := by
  have hd : s.discoveries G = ∅ := by
    ext v
    simp [h]
  ext v <;> simp [h, hd]

end ExplorationState

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)

/-- The exploration of `G`: the state after processing `k` vertices. Starting from the empty
state, each step processes the least waiting vertex, or the least unprocessed vertex when none is
waiting. The state is constant once every vertex is processed. -/
noncomputable def explorationState : ℕ → ExplorationState V
  | 0 => ⟨∅, ∅⟩
  | k + 1 => (explorationState k).step G

/-- The exploration walk of `G`: it starts at `0`, and its increment at each step `k` before
every vertex is processed is the number of discoveries minus one. It is constant from step
`Fintype.card V` onwards. -/
noncomputable def explorationWalk (k : ℕ) : ℤ :=
  ∑ i ∈ range (min k (Fintype.card V)), ((#((G.explorationState i).discoveries G) : ℤ) - 1)

/-- A boundary of the exploration of `G` is the initial time or a strict descending record of the
exploration walk. Up to the final step, these are the times at which nothing is waiting, so that
the exploration of a component starts afresh or every vertex has been processed. -/
def IsExplorationBoundary (k : ℕ) : Prop :=
  k = 0 ∨ ∀ j < k, G.explorationWalk k < G.explorationWalk j

theorem isExplorationBoundary_iff {k : ℕ} :
    G.IsExplorationBoundary k ↔ k = 0 ∨ ∀ j < k, G.explorationWalk k < G.explorationWalk j :=
  Iff.rfl

@[simp]
theorem isExplorationBoundary_zero : G.IsExplorationBoundary 0 :=
  Or.inl rfl

@[simp]
theorem explorationState_zero : G.explorationState 0 = ⟨∅, ∅⟩ :=
  (rfl)

@[simp]
theorem explorationState_succ (k : ℕ) :
    G.explorationState (k + 1) = (G.explorationState k).step G :=
  (rfl)

/-- No processed vertex is waiting. -/
theorem disjoint_processed_waiting_explorationState (k : ℕ) :
    Disjoint (G.explorationState k).processed (G.explorationState k).waiting := by
  induction k with
  | zero => simp
  | succ k ih => exact ExplorationState.disjoint_step ih G

/-- The processed vertices after `k` steps are the vertices current at the first `k` steps. -/
theorem processed_explorationState (k : ℕ) :
    (G.explorationState k).processed =
      (range k).biUnion fun i ↦ (G.explorationState i).current := by
  induction k with
  | zero => simp
  | succ k ih => rw [explorationState_succ, ExplorationState.step_processed, ih, range_add_one,
      biUnion_insert, union_comm]

/-- A vertex is processed precisely when it was current at an earlier step. -/
theorem mem_processed_explorationState_iff {k : ℕ} {v : V} :
    v ∈ (G.explorationState k).processed ↔ ∃ i < k, v ∈ (G.explorationState i).current := by
  rw [processed_explorationState, mem_biUnion]
  simp only [mem_range]

/-- The processed vertices increase along the exploration. -/
theorem monotone_processed_explorationState :
    Monotone fun k ↦ (G.explorationState k).processed :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

/-- The discovered vertices, processed or waiting, increase along the exploration. -/
theorem monotone_processed_union_waiting_explorationState :
    Monotone fun k ↦ (G.explorationState k).processed ∪ (G.explorationState k).waiting :=
  monotone_nat_of_le_succ fun k ↦ (G.explorationState k).processed_union_waiting_subset_step G

/-- The neighbours of a processed vertex have been discovered: they are processed or waiting. -/
theorem mem_processed_union_waiting_explorationState_of_adj {k : ℕ} {u v : V}
    (hu : u ∈ (G.explorationState k).processed) (huv : G.Adj u v) :
    v ∈ (G.explorationState k).processed ∪ (G.explorationState k).waiting := by
  obtain ⟨i, hi, hui⟩ := G.mem_processed_explorationState_iff.1 hu
  refine G.monotone_processed_union_waiting_explorationState (Nat.succ_le_of_lt hi) ?_
  simp only [Nat.succ_eq_add_one, explorationState_succ, ExplorationState.step_processed,
    ExplorationState.step_waiting, mem_union, mem_sdiff]
  by_cases hd : v ∈ (G.explorationState i).unseen
  · exact Or.inr (Or.inr (ExplorationState.mem_discoveries.2 ⟨hd, u, hui, huv⟩))
  · grind [ExplorationState.mem_unseen]

/-- The current vertex is not yet processed. -/
theorem disjoint_current_processed_explorationState (k : ℕ) :
    Disjoint (G.explorationState k).current (G.explorationState k).processed :=
  ExplorationState.disjoint_current_processed (G.disjoint_processed_waiting_explorationState k)

/-- Current sets at distinct times are disjoint, including after completion. -/
theorem pairwise_disjoint_current_explorationState :
    Pairwise fun i j ↦ Disjoint (G.explorationState i).current (G.explorationState j).current := by
  refine Pairwise.of_lt ?_
  intro i j hij
  exact (G.disjoint_current_processed_explorationState j).symm.mono_left fun _ hv ↦
    G.mem_processed_explorationState_iff.mpr ⟨i, hij, hv⟩

/-- Up to the final step `Fintype.card V`, exactly `k` vertices are processed after `k`
steps. -/
theorem card_processed_explorationState {k : ℕ} (hk : k ≤ Fintype.card V) :
    #(G.explorationState k).processed = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    rw [explorationState_succ,
      ExplorationState.card_step_processed (G.disjoint_processed_waiting_explorationState k),
      ExplorationState.card_current_eq_one (by omega), ih]

/-- Before every vertex is processed, there is exactly one current vertex. -/
theorem card_current_explorationState {k : ℕ} (hk : k < Fintype.card V) :
    #(G.explorationState k).current = 1 :=
  ExplorationState.card_current_eq_one (by rw [G.card_processed_explorationState hk.le]; exact hk)

/-- The exploration is constant from step `Fintype.card V` onwards. -/
theorem explorationState_of_le {k : ℕ} (hk : Fintype.card V ≤ k) :
    G.explorationState k = G.explorationState (Fintype.card V) := by
  -- After `Fintype.card V` steps every vertex is processed, so no vertex is current.
  have hc : (G.explorationState (Fintype.card V)).current = ∅ :=
    ExplorationState.current_eq_empty_of_processed_eq_univ
      (G.disjoint_processed_waiting_explorationState _)
      (eq_univ_of_card _ (G.card_processed_explorationState le_rfl))
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [explorationState_succ, ih, ExplorationState.step_of_current_eq_empty hc]

/-- Every vertex is processed from step `Fintype.card V` onwards. -/
theorem processed_explorationState_of_le {k : ℕ} (hk : Fintype.card V ≤ k) :
    (G.explorationState k).processed = univ := by
  rw [G.explorationState_of_le hk]
  exact eq_univ_of_card _ (G.card_processed_explorationState le_rfl)

/-- No vertex is waiting from step `Fintype.card V` onwards. -/
theorem waiting_explorationState_of_le {k : ℕ} (hk : Fintype.card V ≤ k) :
    (G.explorationState k).waiting = ∅ :=
  ExplorationState.waiting_eq_empty_of_processed_eq_univ
    (G.disjoint_processed_waiting_explorationState k) (G.processed_explorationState_of_le hk)

/-- No vertex is current from step `Fintype.card V` onwards. -/
theorem current_explorationState_of_le {k : ℕ} (hk : Fintype.card V ≤ k) :
    (G.explorationState k).current = ∅ :=
  ExplorationState.current_eq_empty_of_processed_eq_univ
    (G.disjoint_processed_waiting_explorationState k) (G.processed_explorationState_of_le hk)

/-- Every vertex is the current vertex at exactly one step of the exploration. -/
theorem existsUnique_current_explorationState_eq_singleton (v : V) :
    ∃! k, (G.explorationState k).current = {v} := by
  obtain ⟨i, -, hi⟩ : ∃ i < Fintype.card V, v ∈ (G.explorationState i).current := by
    rw [← G.mem_processed_explorationState_iff, G.processed_explorationState_of_le le_rfl]
    exact mem_univ v
  refine ⟨i, eq_singleton_iff_unique_mem.2
    ⟨hi, fun x hx ↦ card_le_one_iff.1 ExplorationState.card_current_le_one hx hi⟩, fun j hj ↦ ?_⟩
  have hj' : v ∈ (G.explorationState j).current := hj ▸ mem_singleton_self v
  by_contra hne
  exact Finset.disjoint_left.1 (G.pairwise_disjoint_current_explorationState hne) hj' hi

@[simp]
theorem explorationWalk_zero : G.explorationWalk 0 = 0 := by
  simp [explorationWalk]

/-- Before every vertex is processed, the exploration walk moves by the number of discoveries
minus one. -/
theorem explorationWalk_succ {k : ℕ} (hk : k < Fintype.card V) :
    G.explorationWalk (k + 1) =
      G.explorationWalk k + #((G.explorationState k).discoveries G) - 1 := by
  rw [explorationWalk, explorationWalk, min_eq_left hk, min_eq_left hk.le, sum_range_succ]
  ring

/-- The exploration walk is constant from step `Fintype.card V` onwards. -/
theorem explorationWalk_of_le {k : ℕ} (hk : Fintype.card V ≤ k) :
    G.explorationWalk k = G.explorationWalk (Fintype.card V) := by
  rw [explorationWalk, explorationWalk, min_eq_right hk, min_self]

/-- The reflection identity and the characterization of boundaries, proved together by
induction along the exploration. -/
private theorem slots_eq_and_waiting_eq_empty_iff {k : ℕ} (hk : k ≤ Fintype.card V) :
    ((G.explorationState k).slots : ℤ) =
        G.explorationWalk k - (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk ∧
      ((G.explorationState k).waiting = ∅ ↔ G.IsExplorationBoundary k) := by
  induction k with
  | zero => simp [ExplorationState.slots, IsExplorationBoundary]
  | succ k ih =>
    obtain ⟨ih, -⟩ := ih (by omega)
    have hk' : k < Fintype.card V := by omega
    have hw := ExplorationState.card_step_waiting (s := G.explorationState k) G
    rw [← explorationState_succ] at hw
    have hS := G.explorationWalk_succ hk'
    have hm : (range (k + 1 + 1)).inf' nonempty_range_add_one G.explorationWalk =
        min ((range (k + 1)).inf' nonempty_range_add_one G.explorationWalk)
          (G.explorationWalk (k + 1)) := by
      rw [inf'_congr nonempty_range_add_one (range_add_one (n := k + 1)) fun _ _ ↦ rfl,
        inf'_insert, min_comm]
    have hs := (G.explorationState (k + 1)).slots_eq_card_waiting_sub_one
    set m := (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk
    have hb : G.IsExplorationBoundary (k + 1) ↔ G.explorationWalk (k + 1) < m := by
      simp [IsExplorationBoundary, m]
    rw [hb, ← card_eq_zero]
    omega

/-- Up to the final step `Fintype.card V`, a step `k` is a boundary of the exploration exactly
when nothing is waiting: the boundaries are the restarts, together with the final step. -/
theorem waiting_explorationState_eq_empty_iff {k : ℕ} (hk : k ≤ Fintype.card V) :
    (G.explorationState k).waiting = ∅ ↔ G.IsExplorationBoundary k :=
  (G.slots_eq_and_waiting_eq_empty_iff hk).2

/-- The final step `Fintype.card V` is a boundary of the exploration. -/
theorem isExplorationBoundary_card : G.IsExplorationBoundary (Fintype.card V) :=
  (G.waiting_explorationState_eq_empty_iff le_rfl).1 (G.waiting_explorationState_of_le le_rfl)

variable {G} in
/-- No boundary comes after the final step `Fintype.card V`, since the walk is constant from
there on. -/
theorem IsExplorationBoundary.le_card {k : ℕ} (hk : G.IsExplorationBoundary k) :
    k ≤ Fintype.card V := by
  by_contra! h
  rcases hk with hk | hk
  · omega
  · exact (hk _ h).ne (G.explorationWalk_of_le h.le)

/-- Before every vertex is processed, the number of waiting vertices after step `k + 1` is one
more than the height of the exploration walk above its minimum over the first `k + 1` times. -/
theorem card_waiting_explorationState_succ {k : ℕ} (hk : k < Fintype.card V) :
    (#(G.explorationState (k + 1)).waiting : ℤ) =
      G.explorationWalk (k + 1) -
        (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk + 1 := by
  have hw := ExplorationState.card_step_waiting (s := G.explorationState k) G
  rw [← explorationState_succ] at hw
  have := (G.slots_eq_and_waiting_eq_empty_iff hk.le).1
  have := G.explorationWalk_succ hk
  omega

/-- At a boundary, the exploration walk reaches a new minimum exactly one below the previous
one. -/
theorem explorationWalk_succ_of_isExplorationBoundary {k : ℕ}
    (h : G.IsExplorationBoundary (k + 1)) :
    G.explorationWalk (k + 1) =
      (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk - 1 := by
  have hk : k < Fintype.card V := h.le_card
  have := G.card_waiting_explorationState_succ hk
  rw [(G.waiting_explorationState_eq_empty_iff hk).2 h, card_empty] at this
  omega

/-- The reflection identity: the number of waiting vertices other than the current one is the
height of the exploration walk above its running minimum. -/
theorem slots_explorationState (k : ℕ) :
    ((G.explorationState k).slots : ℤ) =
      G.explorationWalk k - (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk := by
  rcases le_or_gt k (Fintype.card V) with hk | hk
  · exact (G.slots_eq_and_waiting_eq_empty_iff hk).1
  -- After the final step nothing waits, and the walk stays at its final minimum.
  have hb := G.isExplorationBoundary_card
  have hmin : (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk =
      G.explorationWalk (Fintype.card V) := by
    refine le_antisymm (inf'_le _ (mem_range.2 (by omega))) (le_inf' _ _ fun j _ ↦ ?_)
    rcases lt_or_ge j (Fintype.card V) with hj' | hj'
    · rcases hb with hb | hb
      · omega
      · exact (hb j hj').le
    · exact (G.explorationWalk_of_le hj').ge
  rw [ExplorationState.slots_eq_card_waiting_sub_one, G.waiting_explorationState_of_le hk.le, hmin,
    G.explorationWalk_of_le hk.le]
  simp

/-- Before every vertex is processed, the unseen vertices at step `k` number
`Fintype.card V - k - 1` minus the other waiting vertices. -/
theorem card_unseen_explorationState {k : ℕ} (hk : k < Fintype.card V) :
    #(G.explorationState k).unseen + k + 1 + (G.explorationState k).slots = Fintype.card V := by
  have := ExplorationState.card_unseen_add (G.disjoint_processed_waiting_explorationState k)
  rwa [G.card_processed_explorationState hk.le, G.card_current_explorationState hk] at this

variable {G} in
/-- The number of unseen vertices at step `k` is determined by the exploration walk up to `k`. -/
theorem card_unseen_explorationState_eq_of_explorationWalk_eq
    {H : SimpleGraph V} {k : ℕ} (h : ∀ i ≤ k, H.explorationWalk i = G.explorationWalk i) :
    #(H.explorationState k).unseen = #(G.explorationState k).unseen := by
  rcases lt_or_ge k (Fintype.card V) with hk | hk
  · have hinf : (range (k + 1)).inf' nonempty_range_add_one H.explorationWalk =
        (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk :=
      inf'_congr _ rfl fun i hi ↦ h i (mem_range_succ_iff.1 hi)
    have := H.slots_explorationState k
    have := G.slots_explorationState k
    have := H.card_unseen_explorationState hk
    have := G.card_unseen_explorationState hk
    have := h k le_rfl
    omega
  · congr 1
    ext v
    simp [H.processed_explorationState_of_le hk, G.processed_explorationState_of_le hk]

/-- The exploration walk of the edgeless graph decreases by one at each step until every vertex
is processed. -/
theorem explorationWalk_bot {k : ℕ} (hk : k ≤ Fintype.card V) :
    (⊥ : SimpleGraph V).explorationWalk k = -k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : ((⊥ : SimpleGraph V).explorationState k).discoveries ⊥ = ∅ := by
      ext v
      simp
    rw [explorationWalk_succ _ (by omega), ih (by omega), hd, card_empty]
    push_cast
    ring

end SimpleGraph
