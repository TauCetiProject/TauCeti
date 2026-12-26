/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Combinatorics.SimpleGraph.Prufer

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Counting labelled trees with prescribed vertex degrees

The Prüfer correspondence (`TauCeti/Combinatorics/SimpleGraph/Prufer.lean`) matches trees on a
finite type `V` with `n ≥ 2` vertices against sequences `Fin (n - 2) → V` so that every vertex `v`
occurs `deg v - 1` times in the sequence. This file evaluates the resulting sequence count as a
multinomial coefficient and deduces the exact count of labelled trees with prescribed degrees:

* `Function.card_forall_occCount_eq_multinomial`: when `∑ s, k s = Fintype.card X`, the functions
  `f : X → S` in which every `s : S` occurs `k s` times number `Nat.multinomial Finset.univ k`.
* `Function.card_forall_occCount_eq_zero_of_sum_ne`: when `∑ s, k s ≠ Fintype.card X`, no such
  function exists.
* `SimpleGraph.card_isTree_degree_eq`: on a finite vertex type `V`, for `d : V → ℕ` with
  `∀ v, 1 ≤ d v` and `(∑ v, d v) + 2 = 2 * Fintype.card V`, the trees on `V` in which every vertex
  `v` has degree `d v` number `Nat.multinomial Finset.univ fun v => d v - 1`.
* `SimpleGraph.card_isTree_degree_eq_zero_of_exists_zero` and
  `SimpleGraph.card_isTree_degree_eq_zero_of_sum_ne`: on `n ≥ 2` vertices, if some prescribed degree
  is `0` or the degree sum fails to equal `2 * (n - 1)`, no tree realizes `d`.
* `SimpleGraph.card_isTree_degree_eq_ite`: the complete degree-count formula for `2 ≤ #V`, combining
  the feasible multinomial count with the infeasible zero cases.

## References

* M. T. Keller and W. T. Trotter, *Applied Combinatorics*, 2017 edition, Section 5.6, Theorem 5.39.
* J. W. Moon, *Counting Labelled Trees*, Canadian Mathematical Congress, 1970, Chapter 2.
-/

public section

open Finset
open scoped Nat

namespace Function

variable {X S : Type*}

/-- When `∑ s, k s = Fintype.card X`, the functions `f : X → S` in which every value `s` occurs
`k s` times are counted by the multinomial coefficient `Nat.multinomial Finset.univ k`. -/
theorem card_forall_occCount_eq_multinomial [Fintype X] [Fintype S] (k : S → ℕ)
    (hk : ∑ s, k s = Fintype.card X) :
    Nat.card {f : X → S // ∀ s, occCount f s = k s} = Nat.multinomial Finset.univ k := by
  classical
  let σ : Multiset S := Finset.univ.sum fun s ↦ Multiset.replicate (k s) s
  have hcount (s : S) : σ.count s = k s := by
    simp [σ, Multiset.count_sum', Multiset.count_replicate]
  have hcard : σ.card = Fintype.card X := by
    simp [σ, hk]
  have heq : {f : X → S // ∀ s, occCount f s = k s} ≃
      {f : X → S // Finset.univ.val.map f = σ} :=
    Equiv.subtypeEquivRight fun f ↦ by
      simp only [occCount_eq_count_map_univ, Multiset.ext, hcount]
  have hprod : ∏ y ∈ σ.toFinset, (σ.count y)! = ∏ y : S, (k y)! := by
    rw [← Finset.prod_subset (Finset.subset_univ σ.toFinset)]
    · exact Finset.prod_congr rfl fun y _ ↦ by rw [hcount]
    · intro y _ hy
      have h0 : k y = 0 := by
        rw [← hcount y]
        exact Multiset.count_eq_zero.mpr (by simpa using hy)
      simp [h0]
  have hmul := Nat.card_subtype_map_univ_eq_mul_prod_factorial (X := X) hcard
  rw [← Nat.card_congr heq, hprod] at hmul
  have hspec := Nat.multinomial_spec Finset.univ k
  rw [hk, mul_comm] at hspec
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (hmul.trans hspec.symm)

/-- If the prescribed occurrence counts do not sum to `Fintype.card X`, no function `X → S`
realizes them. -/
theorem card_forall_occCount_eq_zero_of_sum_ne [Fintype X] [Fintype S] (k : S → ℕ)
    (hk : ∑ s, k s ≠ Fintype.card X) :
    Nat.card {f : X → S // ∀ s, occCount f s = k s} = 0 := by
  have : IsEmpty {f : X → S // ∀ s, occCount f s = k s} := by
    refine ⟨fun f ↦ hk ?_⟩
    have hsum := sum_occCount_eq_card f.val (T := Finset.univ) fun _ ↦ mem_univ _
    rw [Nat.card_eq_fintype_card] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl fun s _ ↦ (f.property s).symm
  exact Nat.card_of_isEmpty

end Function

namespace SimpleGraph

variable {V : Type*}

/-- **Trees with prescribed degrees.** For positive integers `d v` with sum `2 * (n - 1)` on a
finite type `V` with `n` elements, the number of trees in which every vertex `v` has degree `d v`
is the multinomial coefficient `(n - 2)! / ∏ v, (d v - 1)!`. -/
theorem card_isTree_degree_eq [Fintype V] (d : V → ℕ) (hd : ∀ v, 1 ≤ d v)
    (hsum : (∑ v, d v) + 2 = 2 * Fintype.card V) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} =
      Nat.multinomial Finset.univ fun v => d v - 1 := by
  have hcard_le : Fintype.card V ≤ ∑ v, d v := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hd v
  have hV : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
  let k : V → ℕ := fun v ↦ d v - 1
  have hk_add (v : V) : k v + 1 = d v := Nat.sub_add_cancel (hd v)
  have hk_sum : ∑ v, k v = Fintype.card (Fin (Fintype.card V - 2)) := by
    have hadd : (∑ v, k v) + Fintype.card V = ∑ v, d v := by
      simpa [Finset.sum_add_distrib] using Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦
        hk_add v
    rw [Fintype.card_fin]
    omega
  have heq : {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} ≃
      {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ by rw [hk_add v]
  rw [Nat.card_congr heq, card_isTree_degree_eq_card_forall_occCount_eq hV k,
    Function.card_forall_occCount_eq_multinomial k hk_sum]

/-- On a nontrivial finite vertex type, no tree has a vertex of degree `0`. -/
theorem card_isTree_degree_eq_zero_of_exists_zero [Finite V] [Nontrivial V] {d : V → ℕ}
    (hd : ∃ v, d v = 0) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} = 0 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := hd
  have : IsEmpty {T : SimpleGraph V // T.IsTree ∧ ∀ w, (T.neighborSet w).ncard = d w} := by
    refine ⟨fun T ↦ ?_⟩
    have hpos : 0 < (T.val.neighborSet v).ncard := by
      rw [ncard_neighborSet]
      exact T.property.1.connected.preconnected.degree_pos_of_nontrivial v
    have h0 := T.property.2 v
    omega
  exact Nat.card_of_isEmpty

/-- On a finite vertex type with at least two vertices, no tree realizes a degree sequence whose sum
does not satisfy `(∑ v, d v) + 2 = 2 * Fintype.card V`. -/
theorem card_isTree_degree_eq_zero_of_sum_ne [Fintype V] (hV : 2 ≤ Fintype.card V) {d : V → ℕ}
    (hsum : (∑ v, d v) + 2 ≠ 2 * Fintype.card V) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} = 0 := by
  by_cases hd : ∀ v, 1 ≤ d v
  · have hV' : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
    let k : V → ℕ := fun v ↦ d v - 1
    have hk_add (v : V) : k v + 1 = d v := Nat.sub_add_cancel (hd v)
    have hk_ne : ∑ v, k v ≠ Fintype.card (Fin (Fintype.card V - 2)) := by
      have hadd : (∑ v, k v) + Fintype.card V = ∑ v, d v := by
        simpa [Finset.sum_add_distrib] using Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦
          hk_add v
      rw [Fintype.card_fin]
      omega
    have heq : {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} ≃
        {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} :=
      Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ by rw [hk_add v]
    rw [Nat.card_congr heq, card_isTree_degree_eq_card_forall_occCount_eq hV' k,
      Function.card_forall_occCount_eq_zero_of_sum_ne k hk_ne]
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    push Not at hd
    obtain ⟨v, hv⟩ := hd
    exact card_isTree_degree_eq_zero_of_exists_zero ⟨v, by omega⟩

/-- Complete degree-count formula on a finite type with at least two vertices: the count of trees
with degree sequence `d` is `Nat.multinomial Finset.univ (fun v ↦ d v - 1)` when every `d v ≥ 1`
and `(∑ v, d v) + 2 = 2 * Fintype.card V`, and `0` otherwise. -/
theorem card_isTree_degree_eq_ite [Fintype V] (hV : 2 ≤ Fintype.card V) (d : V → ℕ)
    [Decidable ((∀ v, 1 ≤ d v) ∧ (∑ v, d v) + 2 = 2 * Fintype.card V)] :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} =
      if (∀ v, 1 ≤ d v) ∧ (∑ v, d v) + 2 = 2 * Fintype.card V then
        Nat.multinomial Finset.univ fun v => d v - 1
      else 0 := by
  split_ifs with h
  · exact card_isTree_degree_eq d h.1 h.2
  · by_cases hd : ∀ v, 1 ≤ d v
    · exact card_isTree_degree_eq_zero_of_sum_ne hV (fun hs ↦ h ⟨hd, hs⟩)
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      push Not at hd
      obtain ⟨v, hv⟩ := hd
      exact card_isTree_degree_eq_zero_of_exists_zero ⟨v, by omega⟩

end SimpleGraph
