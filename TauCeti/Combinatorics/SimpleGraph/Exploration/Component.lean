/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Combinatorics.SimpleGraph.Exploration.Basic

/-!
# The exploration of the component of a vertex, or of several vertices

On a finite linearly ordered vertex type, the number of vertices reachable from a set `A` of
vertices is read off the exploration of `TauCeti.ExplorationState.step` started with `A` waiting
and nothing processed: at least `k` vertices are reachable from `A` exactly when some vertex is
still waiting at each of the times `0, …, k - 1`. While some vertex is waiting, each step
processes one vertex reachable from `A`, and the processed vertices have no neighbours outside the
processed and waiting ones; so when nothing is waiting the processed vertices are all the vertices
reachable from `A`. For `A = {v}` this is the size `G.componentSize v` of the component of `v`.

## Main results

* `SimpleGraph.le_ncard_setOf_exists_reachable_iff_forall_waiting_nonempty`: at least `k` vertices
  are reachable from `A` exactly when the exploration started at `A` has a waiting vertex at every
  time before `k`.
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

/-- One step of the exploration of the vertices reachable from `A`, from a state with a waiting
vertex, keeps `A` discovered, the discovered vertices reachable from `A`, and the neighbours of the
processed vertices discovered; it processes one more vertex. -/
private theorem step_invariant {A : Finset V} {s : ExplorationState V} (hne : s.waiting.Nonempty)
    (hd : Disjoint s.processed s.waiting) (hA : A ⊆ s.processed ∪ s.waiting)
    (hr : ∀ x ∈ s.processed ∪ s.waiting, ∃ a ∈ A, G.Reachable a x)
    (hc : ∀ x ∈ s.processed, ∀ y, G.Adj x y → y ∈ s.processed ∪ s.waiting) :
    #(s.step G).processed = #s.processed + 1 ∧
      A ⊆ (s.step G).processed ∪ (s.step G).waiting ∧
      (∀ x ∈ (s.step G).processed ∪ (s.step G).waiting, ∃ a ∈ A, G.Reachable a x) ∧
      ∀ x ∈ (s.step G).processed, ∀ y, G.Adj x y →
        y ∈ (s.step G).processed ∪ (s.step G).waiting := by
  have hcand := candidates_eq_waiting hne
  set w := s.candidates.min' (hcand ▸ hne)
  have hcur : s.current = {w} := current_eq_singleton_min' _
  have hw : w ∈ s.waiting := current_subset_waiting hne (hcur ▸ mem_singleton_self w)
  obtain ⟨a, ha, hrw⟩ : ∃ a ∈ A, G.Reachable a w := hr w (mem_union_right _ hw)
  refine ⟨by rw [card_step_processed hd, hcur, card_singleton], ?_, ?_, ?_⟩
  · exact hA.trans (processed_union_waiting_subset_step G)
  · intro x hx
    simp only [step_processed, step_waiting, hcur, mem_union, mem_sdiff, mem_singleton,
      mem_discoveries, exists_eq_left] at hx
    rcases hx with (hx | rfl) | (⟨hx, -⟩ | ⟨-, hx⟩)
    · exact hr x (mem_union_left _ hx)
    · exact ⟨a, ha, hrw⟩
    · exact hr x (mem_union_right _ hx)
    · exact ⟨a, ha, hrw.trans hx.reachable⟩
  · intro x hx y hxy
    simp only [step_processed, hcur, mem_union, mem_singleton] at hx
    simp only [step_processed, step_waiting, hcur, mem_union, mem_sdiff, mem_singleton,
      mem_discoveries, mem_unseen, exists_eq_left]
    rcases hx with hx | rfl
    · have := hc x hx y hxy
      simp only [mem_union] at this
      tauto
    · tauto

/-- While some vertex has been waiting at every earlier time, the exploration of the vertices
reachable from `A` has processed one vertex per step, its processed and waiting vertices are
disjoint and reachable from `A`, they contain `A`, and they contain every neighbour of a processed
vertex. -/
private theorem invariant_iterate (A : Finset V) (t : ℕ)
    (h : ∀ t' < t, ((fun s : ExplorationState V ↦ s.step G)^[t'] ⟨∅, A⟩).waiting.Nonempty) :
    let s := (fun s : ExplorationState V ↦ s.step G)^[t] ⟨∅, A⟩
    Disjoint s.processed s.waiting ∧ #s.processed = t ∧ A ⊆ s.processed ∪ s.waiting ∧
      (∀ x ∈ s.processed ∪ s.waiting, ∃ a ∈ A, G.Reachable a x) ∧
      ∀ x ∈ s.processed, ∀ y, G.Adj x y → y ∈ s.processed ∪ s.waiting := by
  induction t with
  | zero => simpa using fun x hx ↦ ⟨x, hx, .rfl⟩
  | succ t ih =>
    obtain ⟨hd, hcard, hA, hr, hc⟩ := ih fun t' ht' ↦ h t' (ht'.trans t.lt_add_one)
    obtain ⟨hcard', hA', hr', hc'⟩ := step_invariant (h t t.lt_add_one) hd hA hr hc
    simp only [Function.iterate_succ_apply']
    exact ⟨disjoint_step hd G, by omega, hA', hr', hc'⟩

/-- **The exploration of the components of several vertices.** At least `k` vertices are reachable
from a set `A` of vertices exactly when the exploration started with `A` waiting and nothing
processed has a waiting vertex at every time `t < k`. -/
theorem le_ncard_setOf_exists_reachable_iff_forall_waiting_nonempty {A : Finset V} {k : ℕ} :
    k ≤ {x | ∃ a ∈ A, G.Reachable a x}.ncard ↔
      ∀ t < k, ((fun s : ExplorationState V ↦ s.step G)^[t] ⟨∅, A⟩).waiting.Nonempty := by
  constructor
  · intro hk t ht
    by_contra hemp
    have hex : ∃ t, ¬ ((fun s : ExplorationState V ↦ s.step G)^[t] ⟨∅, A⟩).waiting.Nonempty :=
      ⟨t, hemp⟩
    obtain ⟨-, hcard, hA, -, hc⟩ :=
      invariant_iterate A (Nat.find hex) fun t' h ↦ not_not.1 (Nat.find_min hex h)
    have hw := not_nonempty_iff_eq_empty.1 (Nat.find_spec hex)
    rw [hw, union_empty] at hA hc
    -- The processed vertices contain `A` and are closed under adjacency.
    have hsub : {x | ∃ a ∈ A, G.Reachable a x} ⊆
        ((fun s : ExplorationState V ↦ s.step G)^[Nat.find hex] ⟨∅, A⟩).processed := by
      rintro x ⟨a, ha, hax⟩
      exact Reachable.imp_of_adj (fun x y hxy hx ↦ hc x hx y hxy) hax (hA ha)
    have := Set.ncard_le_ncard hsub (finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    have := Nat.find_min' hex hemp
    omega
  · intro h
    obtain ⟨-, hcard, -, hr, -⟩ := invariant_iterate A k h
    rw [← hcard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx ↦ hr x (mem_union_left _ hx)) (Set.toFinite _)

/-- **The exploration of a component.** The component of `v` has at least `k` vertices exactly
when the exploration started with `v` waiting and nothing processed has a waiting vertex at
every time `t < k`. -/
theorem le_componentSize_iff_forall_waiting_nonempty {v : V} {k : ℕ} :
    k ≤ G.componentSize v ↔
      ∀ t < k, ((fun s : ExplorationState V ↦ s.step G)^[t] ⟨∅, {v}⟩).waiting.Nonempty := by
  simp [← le_ncard_setOf_exists_reachable_iff_forall_waiting_nonempty, componentSize_eq_ncard]

end SimpleGraph
