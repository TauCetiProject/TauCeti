/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max

/-!
# Exploring a finite graph by least label

Process one vertex per step, adding its previously unseen neighbours to a waiting set.
Choose the least waiting vertex, restarting at the least unprocessed vertex whenever the
waiting set is empty. The state is recorded *before* choosing a new root.

The integer walk with increments given by discoveries minus one retains two pieces of
information needed to study component sizes and surplus edges.

* `SimpleGraph.waiting_eq_empty_iff_forall_explorationWalk_lt` detects the times between
  components as strict descending records, including the initial and terminal times.
* `SimpleGraph.slots_eq_explorationWalk_sub_inf'` counts the other waiting vertices by
  reflection at the running minimum. Each is a potential extra neighbour of the current
  vertex whose edge is irrelevant to the discoveries. A return to the minimum can thus
  occur with one vertex still waiting.

See N. Curien, *A random walk among random graphs*, §7.1, for the exploration walk with
the stack recorded after restarting.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- An exploration state before choosing a vertex. Discovered vertices are either
processed or still waiting to be processed. -/
@[ext]
structure ExplorationState (V : Type*) where
  /-- Vertices whose neighbours have already been queried. -/
  processed : Finset V
  /-- Discovered vertices whose neighbours have yet to be queried. -/
  waiting : Finset V
  /-- No processed vertex is still waiting. -/
  disjoint : Disjoint processed waiting

variable [Fintype V] [LinearOrder V]

namespace ExplorationState

variable (s : ExplorationState V)

/-- Singleton of the least waiting vertex, or the least unprocessed vertex at a restart.
The set is empty when the exploration is complete. -/
def current : Finset V :=
  if h : s.waiting.Nonempty then {s.waiting.min' h}
  else if h : s.processedᶜ.Nonempty then {s.processedᶜ.min' h} else ∅

/-- A nonempty waiting set takes priority over undiscovered vertices. -/
theorem current_of_waiting_nonempty (h : s.waiting.Nonempty) :
    s.current = {s.waiting.min' h} := by
  simp [current, h]

/-- The first vertex of a new component is the least remaining vertex. -/
theorem current_of_waiting_eq_empty (hw : s.waiting = ∅) (h : s.processedᶜ.Nonempty) :
    s.current = {s.processedᶜ.min' h} := by
  simp [current, hw, h]

/-- The current vertex has not been processed yet. -/
theorem disjoint_processed_current : Disjoint s.processed s.current := by
  by_cases hw : s.waiting.Nonempty
  · rw [s.current_of_waiting_nonempty hw]
    exact s.disjoint.mono_right (singleton_subset_iff.mpr (min'_mem _ _))
  by_cases hp : s.processedᶜ.Nonempty
  · rw [s.current_of_waiting_eq_empty (not_nonempty_iff_eq_empty.mp hw) hp]
    exact disjoint_singleton_right.mpr (mem_compl.mp (min'_mem _ _))
  simp [current, hw, hp]

/-- There is exactly one current vertex as long as a vertex remains. -/
theorem card_current (h : s.processed.card < Fintype.card V) : s.current.card = 1 := by
  have hp : s.processedᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  simp [current, hp, apply_dite card]

omit [LinearOrder V] in
/-- A completed state has no waiting vertices. -/
theorem waiting_eq_empty_of_processed_eq_univ (h : s.processed = univ) : s.waiting = ∅ := by
  simpa [Finset.disjoint_left, h, Finset.eq_empty_iff_forall_notMem] using s.disjoint

/-- There is no current vertex exactly when all vertices have been processed. -/
@[simp]
theorem current_eq_empty_iff : s.current = ∅ ↔ s.processed = univ := by
  constructor
  · intro hc
    by_contra hp
    have := s.card_current ((card_lt_iff_ne_univ _).mpr hp)
    simp [hc] at this
  · intro hp
    simp [current, s.waiting_eq_empty_of_processed_eq_univ hp, hp]

/-- Number of other waiting vertices, hence of possible surplus edges at this step. -/
def slots : ℕ := (s.waiting \ s.current).card

/-- Slots count the waiting set with the current vertex removed. -/
theorem slots_def : s.slots = (s.waiting \ s.current).card := by
  rfl

/-- At a restart no waiting vertex is removed, otherwise exactly one is removed. -/
theorem slots_eq_card_waiting_sub_one : s.slots = s.waiting.card - 1 := by
  by_cases h : s.waiting.Nonempty
  · rw [slots, s.current_of_waiting_nonempty h, card_sdiff_of_subset
      (singleton_subset_iff.mpr (min'_mem _ _)), card_singleton]
  simp [slots, not_nonempty_iff_eq_empty.mp h]

/-- Vertices eligible for discovery after selecting the current vertex. -/
def unseen : Finset V := (s.processed ∪ (s.waiting ∪ s.current))ᶜ

/-- A query can only concern a vertex outside all three distinguished sets. -/
@[simp]
theorem mem_unseen {v : V} :
    v ∈ s.unseen ↔ v ∉ s.processed ∧ v ∉ s.waiting ∧ v ∉ s.current := by
  simp [unseen]

/-- The unseen, processed, current and remaining waiting vertices partition the graph. -/
theorem card_unseen_add_card_processed_add_card_current_add_slots :
    s.unseen.card + s.processed.card + s.current.card + s.slots = Fintype.card V := by
  have h := card_compl_add_card (s.processed ∪ (s.waiting ∪ s.current))
  rw [card_union_of_disjoint (disjoint_union_right.mpr
    ⟨s.disjoint, s.disjoint_processed_current⟩), ← card_sdiff_add_card] at h
  unfold unseen slots
  omega

noncomputable section

/-- Newly discovered neighbours. No adjacency between waiting vertices is tested. -/
def fresh (G : SimpleGraph V) : Finset V := by
  classical
  exact s.unseen.filter fun v ↦ ∃ u ∈ s.current, G.Adj u v

/-- Discovery is determined by adjacency to the current vertex on the unseen set. -/
@[simp]
theorem mem_fresh {G : SimpleGraph V} {v : V} :
    v ∈ s.fresh G ↔ v ∈ s.unseen ∧ ∃ u ∈ s.current, G.Adj u v := by
  simp only [fresh, mem_filter]

/-- Processing moves the current vertex to the processed set and adds the discoveries
to the other waiting vertices. -/
def step (G : SimpleGraph V) : ExplorationState V where
  processed := s.processed ∪ s.current
  waiting := (s.waiting \ s.current) ∪ s.fresh G
  disjoint := by
    rw [Finset.disjoint_left]
    have hd := Finset.disjoint_left.mp s.disjoint
    simp only [mem_union, mem_sdiff, mem_fresh, mem_unseen]
    grind

variable (G : SimpleGraph V)

/-- The processed set after one step. -/
@[simp]
theorem processed_step : (s.step G).processed = s.processed ∪ s.current := by
  rfl

/-- The waiting set after one step. -/
@[simp]
theorem waiting_step : (s.step G).waiting = (s.waiting \ s.current) ∪ s.fresh G := by
  rfl

/-- The two contributions to the next waiting set are disjoint. -/
theorem card_waiting_step : (s.step G).waiting.card = s.slots + (s.fresh G).card := by
  rw [waiting_step, slots, card_union_of_disjoint]
  simp only [Finset.disjoint_left, mem_sdiff, mem_fresh, mem_unseen]
  grind

/-- Successive states determine the discoveries even without knowing the graph. -/
theorem waiting_step_inter_unseen : (s.step G).waiting ∩ s.unseen = s.fresh G := by
  ext
  simp only [waiting_step, mem_inter, mem_union, mem_sdiff, mem_fresh, mem_unseen]
  grind

end

end ExplorationState

noncomputable section

variable (G : SimpleGraph V) {k : ℕ}

/-- State after `k` steps of least-label exploration, starting with no discovered vertices. -/
def exploration : ℕ → ExplorationState V
  | 0 => ⟨∅, ∅, by simp⟩
  | k + 1 => (exploration k).step G

/-- Initially both sets are empty. -/
@[simp]
theorem exploration_zero : G.exploration 0 = ⟨∅, ∅, by simp⟩ := by
  rfl

/-- Each successive state is obtained by processing the current vertex. -/
theorem exploration_succ (k : ℕ) :
    G.exploration (k + 1) = (G.exploration k).step G := by
  rfl

/-- Processed vertices remain processed. -/
theorem monotone_exploration_processed : Monotone fun k ↦ (G.exploration k).processed := by
  apply monotone_nat_of_le_succ
  intro k
  rw [exploration_succ, ExplorationState.processed_step]
  exact subset_union_left

/-- Every discovered vertex remains discovered, even across restarts. -/
theorem monotone_exploration_discovered :
    Monotone fun k ↦ (G.exploration k).processed ∪ (G.exploration k).waiting := by
  apply monotone_nat_of_le_succ
  intro k
  rw [exploration_succ, ExplorationState.processed_step, ExplorationState.waiting_step]
  intro v
  simp only [mem_union, mem_sdiff]
  grind

/-- Each step processes one more vertex until all vertices have been processed. -/
@[simp]
theorem card_exploration_processed (k : ℕ) :
    (G.exploration k).processed.card = min k (Fintype.card V) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < Fintype.card V
    · rw [exploration_succ, ExplorationState.processed_step,
        card_union_of_disjoint (G.exploration k).disjoint_processed_current,
        (G.exploration k).card_current (by omega)]
      omega
    have : (G.exploration k).processed.card ≤ (G.exploration (k + 1)).processed.card :=
      card_le_card (G.monotone_exploration_processed (Nat.le_succ k))
    have := (G.exploration (k + 1)).processed.card_le_univ
    omega

/-- All vertices have been processed at the terminal time. -/
@[simp]
theorem exploration_processed_card :
    (G.exploration (Fintype.card V)).processed = univ :=
  eq_univ_of_card _ (by rw [card_exploration_processed, min_self])

/-- There is one current vertex at every step before completion. -/
theorem card_exploration_current (hk : k < Fintype.card V) :
    (G.exploration k).current.card = 1 :=
  (G.exploration k).card_current (by rw [card_exploration_processed]; omega)

/-- The waiting set is empty at completion. -/
@[simp]
theorem exploration_waiting_card :
    (G.exploration (Fintype.card V)).waiting = ∅ :=
  (G.exploration _).waiting_eq_empty_of_processed_eq_univ G.exploration_processed_card

/-- The state stays at its terminal value. -/
theorem exploration_eq_of_card_le (hk : Fintype.card V ≤ k) :
    G.exploration k = G.exploration (Fintype.card V) := by
  have hp := (G.exploration k).processed.eq_univ_of_card
    ((G.card_exploration_processed k).trans (min_eq_right hk))
  exact ExplorationState.ext (hp.trans G.exploration_processed_card.symm)
    (((G.exploration k).waiting_eq_empty_of_processed_eq_univ hp).trans
      G.exploration_waiting_card.symm)

/-- All vertices have been processed exactly from the terminal time onwards. -/
@[simp]
theorem exploration_processed_eq_univ_iff :
    (G.exploration k).processed = univ ↔ Fintype.card V ≤ k := by
  rw [← card_eq_iff_eq_univ,
    card_exploration_processed, min_eq_right_iff]

/-- The number of potential discoveries is determined by time and the slot count. -/
theorem card_exploration_unseen (hk : k < Fintype.card V) :
    (G.exploration k).unseen.card + k + 1 + (G.exploration k).slots = Fintype.card V := by
  have h := (G.exploration k).card_unseen_add_card_processed_add_card_current_add_slots
  rwa [card_exploration_processed, min_eq_left hk.le, G.card_exploration_current hk] at h

/-- Processing time is characterized by entry into the processed set. -/
theorem mem_exploration_processed_iff {v : V} :
    v ∈ (G.exploration k).processed ↔ ∃ i < k, v ∈ (G.exploration i).current := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [exploration_succ, ExplorationState.processed_step, mem_union, ih, Nat.exists_lt_succ_right]

/-- A vertex cannot be current twice. -/
theorem pairwise_disjoint_exploration_current :
    Pairwise fun i j ↦ Disjoint (G.exploration i).current (G.exploration j).current := by
  refine Pairwise.of_lt ?_
  intro i j hij
  exact (G.exploration j).disjoint_processed_current.mono_left fun v hv ↦
    G.mem_exploration_processed_iff.mpr ⟨i, hij, hv⟩

/-- Every vertex is current at exactly one time. -/
theorem existsUnique_mem_exploration_current (v : V) :
    ∃! k, v ∈ (G.exploration k).current := by
  obtain ⟨k, _, hk⟩ := (G.mem_exploration_processed_iff (k := Fintype.card V) (v := v)).mp
    (by simp)
  exact ⟨k, hk, fun j hj ↦ by
    by_contra h
    exact Finset.disjoint_left.mp (G.pairwise_disjoint_exploration_current h) hj hk⟩

/-- The exploration walk sums discoveries minus one over the steps taken so far.
After all vertices have been processed the walk is constant. -/
def explorationWalk (k : ℕ) : ℤ :=
  ∑ i ∈ range (min k (Fintype.card V)), (((G.exploration i).fresh G).card - (1 : ℤ))

/-- The partial sum representation, truncated at the number of vertices. -/
theorem explorationWalk_eq_sum (k : ℕ) :
    G.explorationWalk k =
      ∑ i ∈ range (min k (Fintype.card V)), (((G.exploration i).fresh G).card - (1 : ℤ)) := by
  rfl

/-- The walk starts at the origin. -/
@[simp]
theorem explorationWalk_zero : G.explorationWalk 0 = 0 := by
  simp [explorationWalk]

/-- The walk is frozen after the last step. -/
theorem explorationWalk_eq_of_card_le (hk : Fintype.card V ≤ k) :
    G.explorationWalk k = G.explorationWalk (Fintype.card V) := by
  simp [explorationWalk, min_eq_right hk]

/-- The walk records one fewer than the number of new neighbours at each step. -/
theorem explorationWalk_succ (hk : k < Fintype.card V) :
    G.explorationWalk (k + 1) =
      G.explorationWalk k + (((G.exploration k).fresh G).card - (1 : ℤ)) := by
  simp only [explorationWalk, min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk),
    sum_range_succ]

/-- The reflected walk counts the other waiting vertices, even when a restart is needed. -/
theorem slots_eq_explorationWalk_sub_inf' (k : ℕ) :
    ((G.exploration k).slots : ℤ) = G.explorationWalk k -
      (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk := by
  induction k with
  | zero => simp [ExplorationState.slots_eq_card_waiting_sub_one]
  | succ k ih =>
    have hm : (range (k + 1 + 1)).inf' nonempty_range_add_one G.explorationWalk =
        min (G.explorationWalk (k + 1))
          ((range (k + 1)).inf' nonempty_range_add_one G.explorationWalk) := by
      simp [range_add_one, inf'_insert]
    rw [hm]
    by_cases hk : k < Fintype.card V
    · rw [exploration_succ, ExplorationState.slots_eq_card_waiting_sub_one,
        ExplorationState.card_waiting_step, G.explorationWalk_succ hk]
      omega
    · have h := le_of_not_gt hk
      have hs := h.trans (Nat.le_succ k)
      rw [G.exploration_eq_of_card_le hs, G.explorationWalk_eq_of_card_le hs]
      rw [G.exploration_eq_of_card_le h, G.explorationWalk_eq_of_card_le h] at ih
      omega

/-- The waiting count after a step measures the height above the *previous* minimum
plus one. Thus an empty waiting set corresponds to a drop by precisely one. -/
theorem explorationWalk_succ_eq_inf'_add_card_waiting_sub_one (hk : k < Fintype.card V) :
    G.explorationWalk (k + 1) =
      (range (k + 1)).inf' nonempty_range_add_one G.explorationWalk +
        (G.exploration (k + 1)).waiting.card - 1 := by
  rw [G.explorationWalk_succ hk, exploration_succ, ExplorationState.card_waiting_step]
  have := G.slots_eq_explorationWalk_sub_inf' k
  omega

/-- Before or at completion the waiting set is empty exactly at strict descending
records. This includes time zero, when there are no previous values. -/
theorem waiting_eq_empty_iff_forall_explorationWalk_lt (hk : k ≤ Fintype.card V) :
    (G.exploration k).waiting = ∅ ↔ ∀ j < k, G.explorationWalk k < G.explorationWalk j := by
  cases k with
  | zero => simp
  | succ k =>
    have h := G.explorationWalk_succ_eq_inf'_add_card_waiting_sub_one hk
    rw [← card_eq_zero]
    simp only [← mem_range, ← lt_inf'_iff nonempty_range_add_one]
    omega

/-- The terminal time is a strict descending record. -/
theorem explorationWalk_card_lt (hk : k < Fintype.card V) :
    G.explorationWalk (Fintype.card V) < G.explorationWalk k :=
  (G.waiting_eq_empty_iff_forall_explorationWalk_lt le_rfl).mp G.exploration_waiting_card k hk

/-- In an edgeless graph every step is a restart and lowers the walk by one. -/
@[simp]
theorem explorationWalk_bot (k : ℕ) :
    (⊥ : SimpleGraph V).explorationWalk k = -↑(min k (Fintype.card V)) := by
  have h (s : ExplorationState V) : s.fresh ⊥ = ∅ := by
    ext
    simp
  simp [explorationWalk, h]

end

end SimpleGraph
