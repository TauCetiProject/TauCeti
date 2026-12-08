/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic
public import TauCeti.Combinatorics.SimpleGraph.Johnson
import TauCeti.Data.Finset.Card

/-!
# Johnson graphs are distance-regular

The Johnson graph `J(v, k)` (`TauCeti.johnsonGraph α k`, on the `k`-subsets of a `v`-set `α`) is
distance-regular of diameter `min k (v - k)` for `k ≤ v`. The distance of two `k`-subsets `s`,
`t` is `i = k - |s ∩ t|` (`TauCeti.johnsonGraph_dist`), and a neighbour of `t` arises from `t` by
exchanging an element `a ∈ t` for an element `b ∉ t`. The exchange moves `t` one step farther
from `s` when `a ∈ s ∩ t` and `b ∉ s ∪ t`, which gives `b_i = (k - i)(v - k - i)`, and one step
closer when `a ∈ t \ s` and `b ∈ s \ t`, which gives `c_i = i ^ 2`. Both counts depend only on `i`.

## Main results

* `TauCeti.card_johnsonGraph_adj_dist_eq_add_one`, `TauCeti.card_johnsonGraph_adj_dist_add_one_eq`:
  the numbers of neighbours of `t` one step farther from `s` and one step closer to `s`.
* `TauCeti.johnsonGraph_isDistanceRegular`: for `k ≤ v`, `J(v, k)` is distance-regular of diameter
  `min k (v - k)`.
* `TauCeti.johnsonGraph_intersectionB`: `b_i = (k - i)(v - k - i)` for every `i`.
* `TauCeti.johnsonGraph_intersectionC`, `TauCeti.intersection_johnsonGraph`: `c_i = i ^ 2` for
  `i ≤ k` and `i + k ≤ v`, that is, for `i` up to the diameter.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.4.2,
  p. 179.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

/-- In `J(|α|, k)` the neighbours of `t` one step farther from `s` than `t` arise from `t` by
exchanging an element of `s ∩ t` for an element outside `s ∪ t`; there are
`(k - i)(|α| - k - i)` of them, where `i` is the distance of `s` and `t`. -/
theorem card_johnsonGraph_adj_dist_eq_add_one (s t : {s : Finset α | s.card = k}) :
    #{u | (johnsonGraph α k).Adj t u ∧
        (johnsonGraph α k).dist s u = (johnsonGraph α k).dist s t + 1} =
      (k - (johnsonGraph α k).dist s t) *
        (Fintype.card α - k - (johnsonGraph α k).dist s t) := by
  have hs : #(s : Finset α) = k := s.property
  have ht : #(t : Finset α) = k := t.property
  have hst : #((s : Finset α) ∩ t) ≤ k := (card_le_card inter_subset_left).trans_eq hs
  have hun := card_union_add_card_inter (s : Finset α) t
  have hcard := card_filter_exists_eq_insert_erase t
    (inter_subset_right (s₁ := (s : Finset α))) (B := ((s : Finset α) ∪ t)ᶜ)
    (disjoint_left.2 fun x hx hxt ↦ mem_compl.1 hx (mem_union_right _ hxt))
  rw [card_compl] at hcard
  rw [johnsonGraph_dist, show k - (k - #((s : Finset α) ∩ t)) = #((s : Finset α) ∩ t) by omega,
    show Fintype.card α - k - (k - #((s : Finset α) ∩ t)) =
      Fintype.card α - #((s : Finset α) ∪ t) by omega, ← hcard]
  refine congrArg card (filter_congr fun u _ ↦ ?_)
  have hu : #((s : Finset α) ∩ u) ≤ k := (card_le_card inter_subset_left).trans_eq hs
  simp only [johnsonGraph_dist, johnsonGraph_adj_iff_exists, mem_inter, mem_compl, mem_union,
    not_or]
  constructor
  · rintro ⟨⟨a, ha, b, hb, h⟩, hd⟩
    have := card_inter_insert_erase (s : Finset α) ha hb
    rw [← h] at this
    refine ⟨a, ⟨?_, ha⟩, b, ⟨?_, hb⟩, h⟩ <;> by_contra hc <;> split_ifs at this <;> omega
  · rintro ⟨a, ⟨has, ha⟩, b, ⟨hbs, hb⟩, h⟩
    have := card_inter_insert_erase (s : Finset α) ha hb
    rw [← h] at this
    split_ifs at this
    exact ⟨⟨a, ha, b, hb, h⟩, by omega⟩

/-- In `J(|α|, k)` the neighbours of `t` one step closer to `s` than `t` arise from `t` by
exchanging an element of `t \ s` for an element of `s \ t`; there are `i ^ 2` of them, where `i`
is the distance of `s` and `t`. -/
theorem card_johnsonGraph_adj_dist_add_one_eq (s t : {s : Finset α | s.card = k}) :
    #{u | (johnsonGraph α k).Adj t u ∧
        (johnsonGraph α k).dist s u + 1 = (johnsonGraph α k).dist s t} =
      (johnsonGraph α k).dist s t ^ 2 := by
  have hs : #(s : Finset α) = k := s.property
  have ht : #(t : Finset α) = k := t.property
  have hst : #((s : Finset α) ∩ t) ≤ k := (card_le_card inter_subset_left).trans_eq hs
  have hcard := card_filter_exists_eq_insert_erase t
    (sdiff_subset (s := (t : Finset α)) (t := s)) (B := (s : Finset α) \ t) disjoint_sdiff_self_left
  rw [card_sdiff, card_sdiff, hs, ht, inter_comm (t : Finset α)] at hcard
  rw [johnsonGraph_dist, sq, ← hcard]
  refine congrArg card (filter_congr fun u _ ↦ ?_)
  have hu : #((s : Finset α) ∩ u) ≤ k := (card_le_card inter_subset_left).trans_eq hs
  simp only [johnsonGraph_dist, johnsonGraph_adj_iff_exists, mem_sdiff]
  constructor
  · rintro ⟨⟨a, ha, b, hb, h⟩, hd⟩
    have := card_inter_insert_erase (s : Finset α) ha hb
    rw [← h] at this
    refine ⟨a, ⟨ha, ?_⟩, b, ⟨?_, hb⟩, h⟩ <;> by_contra hc <;> split_ifs at this <;> omega
  · rintro ⟨a, ⟨ha, has⟩, b, ⟨hbs, hb⟩, h⟩
    have := card_inter_insert_erase (s : Finset α) ha hb
    rw [← h] at this
    split_ifs at this
    exact ⟨⟨a, ha, b, hb, h⟩, by omega⟩

/-- **Johnson graphs are distance-regular.** For `k ≤ |α|`, `J(|α|, k)` is distance-regular of
diameter `min k (|α| - k)`. -/
theorem johnsonGraph_isDistanceRegular (hk : k ≤ Fintype.card α) :
    (johnsonGraph α k).IsDistanceRegular ∧
      (johnsonGraph α k).diam = min k (Fintype.card α - k) := by
  refine ⟨(SimpleGraph.isDistanceRegular_def _).2 ⟨johnsonGraph_connected hk,
    fun s t s' t' h ↦ ?_⟩, johnsonGraph_diam α k⟩
  rw [card_johnsonGraph_adj_dist_add_one_eq, card_johnsonGraph_adj_dist_add_one_eq,
    card_johnsonGraph_adj_dist_eq_add_one, card_johnsonGraph_adj_dist_eq_add_one, h]
  exact ⟨rfl, rfl⟩

variable (α k) in
/-- The intersection numbers `b_i` of `J(|α|, k)` are `b_i = (k - i)(|α| - k - i)`, for every `i`
(with natural subtraction: both sides vanish when no two vertices are at distance `i`). -/
theorem johnsonGraph_intersectionB (i : ℕ) :
    (johnsonGraph α k).intersectionB i = (k - i) * (Fintype.card α - k - i) := by
  rw [SimpleGraph.intersectionB_def]
  refine le_antisymm (SimpleGraph.intersectionCount_le_iff.2 fun s t h ↦ ?_) ?_
  · rw [← h]
    exact (card_johnsonGraph_adj_dist_eq_add_one s t).le
  · by_cases hi : i ≤ k ∧ i + k ≤ Fintype.card α
    · obtain ⟨s, t, rfl⟩ := exists_johnsonGraph_dist_eq (α := α) hi.1 hi.2
      rw [← card_johnsonGraph_adj_dist_eq_add_one s t]
      exact SimpleGraph.card_adj_dist_le_intersectionCount s t _
    · have h0 : (k - i) * (Fintype.card α - k - i) = 0 := by
        rw [mul_eq_zero]
        omega
      rw [h0]
      exact Nat.zero_le _

/-- The intersection numbers `c_i` of `J(|α|, k)` are `c_i = i ^ 2`, for `i ≤ k` and
`i + k ≤ |α|`, that is, for `i` up to the diameter. -/
theorem johnsonGraph_intersectionC {i : ℕ} (hi : i ≤ k) (hik : i + k ≤ Fintype.card α) :
    (johnsonGraph α k).intersectionC i = i ^ 2 := by
  obtain ⟨s, t, rfl⟩ := exists_johnsonGraph_dist_eq (α := α) hi hik
  rw [SimpleGraph.intersectionC_def]
  refine le_antisymm (SimpleGraph.intersectionCount_le_iff.2 fun s' t' h ↦ ?_) ?_
  · rw [← h, ← SimpleGraph.card_adj_dist_add_one_eq_card_sub_one (johnsonGraph_preconnected s' t'),
      card_johnsonGraph_adj_dist_add_one_eq]
  · rw [← card_johnsonGraph_adj_dist_add_one_eq s t,
      SimpleGraph.card_adj_dist_add_one_eq_card_sub_one (johnsonGraph_preconnected s t)]
    exact SimpleGraph.card_adj_dist_le_intersectionCount s t _

/-- **The intersection array of `J(|α|, k)`.** For `i ≤ k` and `i + k ≤ |α|`,
`b_i = (k - i)(|α| - k - i)` and `c_i = i ^ 2`. -/
theorem intersection_johnsonGraph {i : ℕ} (hi : i ≤ k) (hik : i + k ≤ Fintype.card α) :
    (johnsonGraph α k).intersectionB i = (k - i) * (Fintype.card α - k - i) ∧
      (johnsonGraph α k).intersectionC i = i ^ 2 :=
  ⟨johnsonGraph_intersectionB α k i, johnsonGraph_intersectionC hi hik⟩

end TauCeti
