/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Exploration.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# The exploration of the component of a vertex

The size of the connected component of a vertex `v` of a graph `G` is `G.componentSize v`, the
number of vertices reachable from `v`. On a finite linearly ordered vertex type it is read off the
exploration of `TauCeti.ExplorationState.step` started with `v` waiting and nothing processed:
the component has at least `k` vertices exactly when some vertex is still waiting at each of the
times `0, …, k - 1`. While some vertex is waiting, each step processes one vertex of the
component, and the processed vertices have no neighbours outside the processed and waiting ones;
so when nothing is waiting the processed vertices form the whole component.

The steps of an exploration only read the adjacency between unprocessed vertices. This is the
locality behind the analysis of the components of random graphs: from a given state, the
future of the exploration is independent of the edges at the processed vertices.

## Main definitions

* `SimpleGraph.componentSize`: the number of vertices of the connected component of a vertex.

## Main results

* `SimpleGraph.componentSize_eq_ncard`: the component size counts the vertices reachable from `v`.
* `SimpleGraph.card_le_componentSize`, `SimpleGraph.componentSize_le_card`: bounds by a finite set
  of reachable vertices, and by a finite set closed under adjacency.
* `SimpleGraph.le_componentSize_iff_forall_waiting_nonempty`: the component of `v` has at least
  `k` vertices exactly when the exploration started at `v` has a waiting vertex at every time
  before `k`.
* `TauCeti.ExplorationState.iterate_step_eq_of_adj_iff`: two graphs with the same adjacency
  between the vertices not yet processed are explored in the same way.
* `TauCeti.ExplorationState.disjoint_discoveries`: only vertices neither processed nor waiting are
  discovered.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.1.1.
-/

public section

open Finset

namespace TauCeti.ExplorationState

variable {V : Type*} [Fintype V] [LinearOrder V] {s : ExplorationState V}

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

/-- Only undiscovered vertices are discovered. -/
theorem disjoint_discoveries (G : SimpleGraph V) :
    Disjoint (s.discoveries G) (s.processed ∪ s.waiting) := by
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  have := mem_unseen.1 (discoveries_subset_unseen G hx)
  simp only [mem_union] at hx'
  tauto

/-- Two graphs with the same adjacency between the vertices that are not processed in the state
`s` are explored in the same way from `s`. -/
theorem iterate_step_eq_of_adj_iff (h : Disjoint s.processed s.waiting) {G G' : SimpleGraph V}
    (hG : ∀ x ∉ s.processed, ∀ y ∉ s.processed, (G.Adj x y ↔ G'.Adj x y)) (t : ℕ) :
    (fun s : ExplorationState V ↦ s.step G)^[t] s = (fun s ↦ s.step G')^[t] s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_eq_step_of_adj_iff h hG]
    refine ih (disjoint_step h G') fun x hx y hy ↦ hG x (fun h ↦ hx ?_) y (fun h ↦ hy ?_)
    all_goals simp [h]

end TauCeti.ExplorationState

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The number of vertices of the connected component of `v` in `G`; it is `0` when that
component is infinite. -/
noncomputable def componentSize (v : V) : ℕ :=
  Nat.card (G.connectedComponentMk v).supp

theorem componentSize_def (v : V) :
    G.componentSize v = Nat.card (G.connectedComponentMk v).supp :=
  (rfl)

/-- The component size of `v` counts the vertices reachable from `v`. -/
theorem componentSize_eq_ncard (v : V) : G.componentSize v = {w | G.Reachable v w}.ncard := by
  rw [componentSize, Nat.card_coe_set_eq]
  congr 1
  ext w
  simp [ConnectedComponent.eq, reachable_comm]

variable {G}

/-- A finite set of vertices reachable from `v` has at most `G.componentSize v` elements. -/
theorem card_le_componentSize [Finite V] {v : V} {s : Finset V}
    (hs : ∀ w ∈ s, G.Reachable v w) : #s ≤ G.componentSize v := by
  rw [componentSize_eq_ncard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hs (Set.toFinite _)

/-- A finite set of vertices that contains `v` and every neighbour of each of its vertices
contains the component of `v`, so it has at least `G.componentSize v` elements. -/
theorem componentSize_le_card {v : V} {s : Finset V} (hv : v ∈ s)
    (hs : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s) : G.componentSize v ≤ #s := by
  rw [componentSize_eq_ncard, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun w ⟨q⟩ ↦ ?_) s.finite_toSet
  have key : ∀ {a b : V}, G.Walk a b → a ∈ s → b ∈ s := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha ↦ ih (hs _ ha _ h)
  exact key q hv

open TauCeti TauCeti.ExplorationState

variable [Fintype V] [LinearOrder V]

/-- One step of the exploration of the component of `v` from a state with a waiting vertex keeps
`v` discovered, the discovered vertices reachable from `v`, and the neighbours of the processed
vertices discovered; it processes one more vertex. -/
private theorem step_invariant {v : V} {s : ExplorationState V} (hne : s.waiting.Nonempty)
    (hd : Disjoint s.processed s.waiting) (hv : v ∈ s.processed ∪ s.waiting)
    (hr : ∀ x ∈ s.processed ∪ s.waiting, G.Reachable v x)
    (hc : ∀ x ∈ s.processed, ∀ y, G.Adj x y → y ∈ s.processed ∪ s.waiting) :
    #(s.step G).processed = #s.processed + 1 ∧
      v ∈ (s.step G).processed ∪ (s.step G).waiting ∧
      (∀ x ∈ (s.step G).processed ∪ (s.step G).waiting, G.Reachable v x) ∧
      ∀ x ∈ (s.step G).processed, ∀ y, G.Adj x y →
        y ∈ (s.step G).processed ∪ (s.step G).waiting := by
  have hcand := candidates_eq_waiting hne
  set w := s.candidates.min' (hcand ▸ hne)
  have hcur : s.current = {w} := current_eq_singleton_min' _
  have hw : w ∈ s.waiting := current_subset_waiting hne (hcur ▸ mem_singleton_self w)
  have hrw : G.Reachable v w := hr w (mem_union_right _ hw)
  refine ⟨by rw [card_step_processed hd, hcur, card_singleton], ?_, ?_, ?_⟩
  · simp only [step_processed, step_waiting, hcur, mem_union, mem_sdiff, mem_singleton] at hv ⊢
    tauto
  · intro x hx
    simp only [step_processed, step_waiting, hcur, mem_union, mem_sdiff, mem_singleton,
      mem_discoveries, exists_eq_left] at hx
    rcases hx with (hx | rfl) | (⟨hx, -⟩ | ⟨-, hx⟩)
    · exact hr x (mem_union_left _ hx)
    · exact hrw
    · exact hr x (mem_union_right _ hx)
    · exact hrw.trans hx.reachable
  · intro x hx y hxy
    simp only [step_processed, hcur, mem_union, mem_singleton] at hx
    simp only [step_processed, step_waiting, hcur, mem_union, mem_sdiff, mem_singleton,
      mem_discoveries, mem_unseen, exists_eq_left]
    rcases hx with hx | rfl
    · have := hc x hx y hxy
      simp only [mem_union] at this
      tauto
    · tauto

/-- While some vertex has been waiting at every earlier time, the exploration of the component
of `v` has processed one vertex per step, its processed and waiting vertices are disjoint and
reachable from `v`, they contain `v`, and they contain every neighbour of a processed vertex. -/
private theorem invariant_iterate (v : V) (t : ℕ)
    (h : ∀ t' < t, ((fun s : ExplorationState V ↦ s.step G)^[t'] ⟨∅, {v}⟩).waiting.Nonempty) :
    let s := (fun s : ExplorationState V ↦ s.step G)^[t] ⟨∅, {v}⟩
    Disjoint s.processed s.waiting ∧ #s.processed = t ∧ v ∈ s.processed ∪ s.waiting ∧
      (∀ x ∈ s.processed ∪ s.waiting, G.Reachable v x) ∧
      ∀ x ∈ s.processed, ∀ y, G.Adj x y → y ∈ s.processed ∪ s.waiting := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hd, hcard, hv, hr, hc⟩ := ih fun t' ht' ↦ h t' (ht'.trans t.lt_add_one)
    obtain ⟨hcard', hv', hr', hc'⟩ := step_invariant (h t t.lt_add_one) hd hv hr hc
    simp only [Function.iterate_succ_apply']
    exact ⟨disjoint_step hd G, by omega, hv', hr', hc'⟩

/-- **The exploration of a component.** The component of `v` has at least `k` vertices exactly
when the exploration started with `v` waiting and nothing processed has a waiting vertex at
every time `t < k`. -/
theorem le_componentSize_iff_forall_waiting_nonempty {v : V} {k : ℕ} :
    k ≤ G.componentSize v ↔
      ∀ t < k, ((fun s : ExplorationState V ↦ s.step G)^[t] ⟨∅, {v}⟩).waiting.Nonempty := by
  constructor
  · intro hk t ht
    by_contra hemp
    have hex : ∃ t, ¬ ((fun s : ExplorationState V ↦ s.step G)^[t] ⟨∅, {v}⟩).waiting.Nonempty :=
      ⟨t, hemp⟩
    obtain ⟨-, hcard, hv, -, hc⟩ :=
      invariant_iterate v (Nat.find hex) fun t' h ↦ not_not.1 (Nat.find_min hex h)
    have hw := not_nonempty_iff_eq_empty.1 (Nat.find_spec hex)
    rw [hw, union_empty] at hv hc
    have := componentSize_le_card hv fun x hx y hxy ↦ hc x hx y hxy
    have := Nat.find_min' hex hemp
    omega
  · intro h
    obtain ⟨-, hcard, -, hr, -⟩ := invariant_iterate v k h
    exact hcard ▸ card_le_componentSize fun x hx ↦ hr x (mem_union_left _ hx)

end SimpleGraph
