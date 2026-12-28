/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import TauCeti.Combinatorics.SimpleGraph.Exploration.Basic

/-!
# Tested pairs and histories of the exploration of a finite graph

At each step the exploration of a finite graph `G` asks which unseen vertices are adjacent to the
current vertex, and nothing else about `G`. This file records the pairs of vertices tested in this
way and proves that they carry exactly the information revealed by the exploration: another graph
has the same successive states up to step `k` as `G` if and only if it has the same edges as `G`
among the pairs tested during the first `k` steps.

Every pair tested before step `k` has an end that is processed after `k` steps. So the pairs tested
at step `k`, and more generally all pairs of unprocessed vertices, are not tested before step `k`.
In a random graph with independent edges they are therefore independent of the history.

## Main definitions

* `TauCeti.ExplorationState.testedPairs`: the pairs joining the current vertex to the unseen
  vertices.
* `SimpleGraph.explorationTestedPairs`: the pairs tested during the first `k` steps of the
  exploration of `G`.
* `SimpleGraph.explorationHistory`: the graphs whose exploration has the same states as that of `G`
  up to step `k`.

## Main results

* `SimpleGraph.mem_explorationHistory_iff_forall_mem_explorationTestedPairs`: a graph has the
  history of `G` through step `k` exactly when it agrees with `G` on the pairs tested before `k`.
* `SimpleGraph.pairwise_disjoint_testedPairs_explorationState`: no pair is tested twice.
* `SimpleGraph.explorationWalk_eq_of_mem_explorationHistory`: the history through step `k`
  determines the exploration walk up to `k`.
* `SimpleGraph.card_unseen_explorationState_eq_of_explorationWalk_eq`: the exploration walk up to
  `k` determines the number of unseen vertices at step `k`.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752 (2024), §7.1,
  Propositions 7.1 and 7.2.
-/

public section

open Finset

namespace TauCeti.ExplorationState

variable {V : Type*} [Fintype V] [LinearOrder V] {s : ExplorationState V} {G H : SimpleGraph V}

/-- The pairs tested when the current vertex is processed: those joining it to an unseen vertex. -/
def testedPairs (s : ExplorationState V) : Finset (Sym2 V) :=
  (s.current ×ˢ s.unseen).image Sym2.mk.uncurry

@[simp]
theorem mem_testedPairs {e : Sym2 V} :
    e ∈ s.testedPairs ↔ ∃ u ∈ s.current, ∃ v ∈ s.unseen, s(u, v) = e := by
  simp [testedPairs, and_assoc]

/-- A tested pair joins two distinct vertices. -/
theorem coe_testedPairs_subset_compl_diagSet (s : ExplorationState V) :
    (s.testedPairs : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  intro e he
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_testedPairs.1 he
  simpa using fun h : u = v ↦ (mem_unseen.1 hv).2.2 (h ▸ hu)

/-- The discoveries of the current vertex determine, and are determined by, the edges among the
tested pairs. -/
theorem discoveries_eq_discoveries_iff :
    s.discoveries H = s.discoveries G ↔
      ∀ e ∈ s.testedPairs, (e ∈ H.edgeSet ↔ e ∈ G.edgeSet) := by
  have h1 {u u' : V} (hu : u ∈ s.current) (hu' : u' ∈ s.current) : u = u' :=
    card_le_one_iff.1 card_current_le_one hu hu'
  simp only [Finset.ext_iff, mem_discoveries, mem_testedPairs]
  constructor
  · rintro h _ ⟨u, hu, v, hv, rfl⟩
    have := h v
    simp only [SimpleGraph.mem_edgeSet]
    grind
  · intro h v
    refine and_congr_right fun hv ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    simpa using h s(u, v) ⟨u, hu, v, hv, rfl⟩

/-- A step leads to the same state for two graphs exactly when they have the same edges among the
tested pairs. -/
theorem step_eq_step_iff :
    s.step H = s.step G ↔ ∀ e ∈ s.testedPairs, (e ∈ H.edgeSet ↔ e ∈ G.edgeSet) := by
  rw [← discoveries_eq_discoveries_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [step_def, step_def, h]⟩
  rw [← step_waiting_inter_unseen, h, step_waiting_inter_unseen]

end TauCeti.ExplorationState

namespace SimpleGraph

open TauCeti TauCeti.ExplorationState

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) {H : SimpleGraph V}
  {i j k : ℕ}

/-! ### The tested pairs -/

/-- The pairs of vertices tested during the first `k` steps of the exploration of `G`. -/
noncomputable def explorationTestedPairs (k : ℕ) : Finset (Sym2 V) :=
  (range k).biUnion fun i ↦ (G.explorationState i).testedPairs

variable {G} in
@[simp]
theorem mem_explorationTestedPairs {e : Sym2 V} :
    e ∈ G.explorationTestedPairs k ↔ ∃ i < k, e ∈ (G.explorationState i).testedPairs := by
  simp only [explorationTestedPairs, mem_biUnion, mem_range]

@[simp]
theorem explorationTestedPairs_zero : G.explorationTestedPairs 0 = ∅ := by
  simp [explorationTestedPairs]

theorem explorationTestedPairs_succ (k : ℕ) :
    G.explorationTestedPairs (k + 1) =
      G.explorationTestedPairs k ∪ (G.explorationState k).testedPairs := by
  rw [explorationTestedPairs, range_add_one, biUnion_insert, union_comm, explorationTestedPairs]

/-- Every tested pair joins two distinct vertices. -/
theorem coe_explorationTestedPairs_subset_compl_diagSet (k : ℕ) :
    (G.explorationTestedPairs k : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  intro e he
  obtain ⟨i, -, hi⟩ := mem_explorationTestedPairs.1 he
  exact coe_testedPairs_subset_compl_diagSet _ hi

variable {G} in
/-- A pair tested during the first `k` steps has an end that is processed after `k` steps. -/
theorem exists_mem_processed_of_mem_explorationTestedPairs {e : Sym2 V}
    (he : e ∈ G.explorationTestedPairs k) : ∃ u ∈ e, u ∈ (G.explorationState k).processed := by
  obtain ⟨i, hi, he⟩ := mem_explorationTestedPairs.1 he
  obtain ⟨u, hu, v, -, rfl⟩ := mem_testedPairs.1 he
  exact ⟨u, Sym2.mem_mk_left u v, G.mem_processed_explorationState_iff.2 ⟨i, hi, hu⟩⟩

/-- The pairs tested at step `k` have not been tested before. -/
theorem disjoint_explorationTestedPairs_testedPairs (k : ℕ) :
    Disjoint (G.explorationTestedPairs k) (G.explorationState k).testedPairs := by
  refine Finset.disjoint_left.2 fun e he he' ↦ ?_
  obtain ⟨x, hx, hxp⟩ := exists_mem_processed_of_mem_explorationTestedPairs he
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_testedPairs.1 he'
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact Finset.disjoint_left.1 (G.disjoint_current_processed_explorationState k) hu hxp
  · exact (mem_unseen.1 hv).1 hxp

/-- No pair is tested at two different steps. -/
theorem pairwise_disjoint_testedPairs_explorationState :
    Pairwise fun i j ↦
      Disjoint (G.explorationState i).testedPairs (G.explorationState j).testedPairs :=
  Pairwise.of_lt fun _ j hij ↦ (G.disjoint_explorationTestedPairs_testedPairs j).mono_left
    fun _ he ↦ mem_explorationTestedPairs.2 ⟨_, hij, he⟩

/-! ### Histories -/

/-- The history of the exploration of `G` through step `k`, as an event: the graphs whose
exploration passes through the same states as that of `G` up to step `k`. -/
def explorationHistory (k : ℕ) : Set (SimpleGraph V) :=
  {H | ∀ j ≤ k, H.explorationState j = G.explorationState j}

variable {G}

theorem mem_explorationHistory :
    H ∈ G.explorationHistory k ↔ ∀ j ≤ k, H.explorationState j = G.explorationState j :=
  Iff.rfl

variable (G) in
@[simp]
theorem mem_explorationHistory_self (k : ℕ) : G ∈ G.explorationHistory k :=
  fun _ _ ↦ rfl

/-- Two graphs have the same history exactly when one belongs to the history of the other. -/
theorem explorationHistory_eq_explorationHistory_iff :
    H.explorationHistory k = G.explorationHistory k ↔ H ∈ G.explorationHistory k := by
  refine ⟨fun h ↦ h ▸ H.mem_explorationHistory_self k, fun h ↦ Set.ext fun K ↦ ?_⟩
  exact forall₂_congr fun j hj ↦ by rw [h j hj]

variable (G) in
/-- The graphs with the same history as `G` are those in the history of `G`: histories are the
fibres of the map sending a graph to its history. -/
theorem preimage_explorationHistory_singleton (k : ℕ) :
    (fun H : SimpleGraph V ↦ H.explorationHistory k) ⁻¹' {G.explorationHistory k} =
      G.explorationHistory k :=
  Set.ext fun _ ↦ explorationHistory_eq_explorationHistory_iff

variable (G) in
/-- The history becomes more precise as the exploration proceeds. -/
theorem antitone_explorationHistory : Antitone G.explorationHistory :=
  fun _ _ hkl _ hH j hj ↦ hH j (hj.trans hkl)

/-- **The exact information in a history.** The exploration of `H` passes through the same states
as that of `G` up to step `k` if and only if `H` and `G` have the same edges among the pairs tested
by the exploration of `G` during its first `k` steps. -/
theorem mem_explorationHistory_iff_forall_mem_explorationTestedPairs :
    H ∈ G.explorationHistory k ↔
      ∀ e ∈ G.explorationTestedPairs k, (e ∈ H.edgeSet ↔ e ∈ G.edgeSet) := by
  induction k with
  | zero => simp [mem_explorationHistory]
  | succ k ih =>
    have hsucc : H ∈ G.explorationHistory (k + 1) ↔
        H ∈ G.explorationHistory k ∧ H.explorationState (k + 1) = G.explorationState (k + 1) := by
      simp only [mem_explorationHistory, Nat.le_succ_iff, or_imp, forall_and, forall_eq]
    simp only [hsucc, explorationTestedPairs_succ, mem_union, or_imp, forall_and, ← ih]
    refine and_congr_right fun h ↦ ?_
    rw [explorationState_succ, explorationState_succ, h k le_rfl, step_eq_step_iff]

/-- The discoveries at a step before `k` are determined by the history through step `k`. -/
theorem discoveries_eq_of_mem_explorationHistory (hH : H ∈ G.explorationHistory k) (hi : i < k) :
    (H.explorationState i).discoveries H = (G.explorationState i).discoveries G := by
  rw [← step_waiting_inter_unseen, ← step_waiting_inter_unseen, ← explorationState_succ,
    ← explorationState_succ, hH i hi.le, hH (i + 1) hi]

/-- The exploration walk up to `k` is determined by the history through step `k`. -/
theorem explorationWalk_eq_of_mem_explorationHistory (hH : H ∈ G.explorationHistory k)
    (hj : j ≤ k) : H.explorationWalk j = G.explorationWalk j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases lt_or_ge j (Fintype.card V) with hjV | hjV
    · rw [H.explorationWalk_succ hjV, G.explorationWalk_succ hjV, ih (by omega),
        discoveries_eq_of_mem_explorationHistory hH hj]
    · rw [H.explorationWalk_of_le (by omega), G.explorationWalk_of_le (by omega),
        ← H.explorationWalk_of_le hjV, ← G.explorationWalk_of_le hjV, ih (by omega)]

/-- The number of unseen vertices at step `k` is determined by the exploration walk up to `k`. -/
theorem card_unseen_explorationState_eq_of_explorationWalk_eq
    (h : ∀ i ≤ k, H.explorationWalk i = G.explorationWalk i) :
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

end SimpleGraph
