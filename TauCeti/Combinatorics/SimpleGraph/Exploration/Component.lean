/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Combinatorics.SimpleGraph.Exploration.Basic

/-!
# The exploration of the component of a vertex

On a finite linearly ordered vertex type, the size `G.componentSize v` of the component of a
vertex `v` is read off the exploration of `TauCeti.ExplorationState.step` started with `v`
waiting and nothing processed: the component has at least `k` vertices exactly when some vertex
is still waiting at each of the times `0, …, k - 1`. While some vertex is waiting, each step
processes one vertex of the component, and the processed vertices have no neighbours outside the
processed and waiting ones; so when nothing is waiting the processed vertices form the whole
component.

## Main results

* `SimpleGraph.le_componentSize_iff_forall_waiting_nonempty`: the component of `v` has at least
  `k` vertices exactly when the exploration started at `v` has a waiting vertex at every time
  before `k`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), §4.1.1.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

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
  · exact processed_union_waiting_subset_step G hv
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
