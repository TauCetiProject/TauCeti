/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Prufer
public import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Counting labelled trees with prescribed vertex degrees

For a positive degree sequence `d` with sum `2 * (n - 1)` on `n ≥ 2` vertices,
`SimpleGraph.card_isTree_degree_eq_eq_multinomial` counts the trees realizing `d`.
The Prüfer correspondence reduces the problem to counting words in which the letter
`v` occurs `d v - 1` times. The multinomial count is then the one for words.

The sum obstruction `SimpleGraph.card_isTree_degree_eq_eq_zero_of_sum_ne` works for
every finite vertex type by the degree sum formula. A zero degree rules out a tree
on a nontrivial type. `SimpleGraph.card_isTree_degree_eq_eq_ite` combines these cases
for all finite types except a singleton, where the one tree has degree zero.

## References

* M. T. Keller and W. T. Trotter, *Applied Combinatorics*, 2017 edition, Section 5.6, Theorem 5.39.
* J. W. Moon, *Counting Labelled Trees*, Canadian Mathematical Congress, 1970, Chapter 2.
-/

public section

open Finset
namespace SimpleGraph

variable {V : Type*}

/-- **Trees with prescribed degrees.** For positive integers `d v` with sum `2 * (n - 1)` on a
finite type `V` with `n` elements, the number of trees in which every vertex `v` has degree `d v`
is the multinomial coefficient `(n - 2)! / ∏ v, (d v - 1)!`. -/
theorem card_isTree_degree_eq_eq_multinomial [Fintype V] (d : V → ℕ) (hd : ∀ v, 1 ≤ d v)
    (hsum : (∑ v, d v) + 2 = 2 * Fintype.card V) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} =
      Nat.multinomial Finset.univ fun v => d v - 1 := by
  classical
  have hcard_le : Fintype.card V ≤ ∑ v, d v := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hd v
  have hV : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
  let k : V → ℕ := fun v ↦ d v - 1
  have hk_add (v : V) : k v + 1 = d v := Nat.sub_add_cancel (hd v)
  have hk_sum : ∑ v, k v = Fintype.card V - 2 := by
    have hadd : (∑ v, k v) + Fintype.card V = ∑ v, d v := by
      simpa [Finset.sum_add_distrib] using Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦
        hk_add v
    omega
  have heq : {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} ≃
      {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ by rw [hk_add v]
  rw [Nat.card_congr heq, card_isTree_degree_eq_card_forall_occCount_eq hV k,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Function.occCount_eq_card_filter]
  exact (Finset.card_filter_forall_card_filter_eq (Fintype.card V - 2) k).trans (ite_eq_left hk_sum)

/-- On a nontrivial finite vertex type, no tree has a vertex of degree `0`. -/
theorem card_isTree_degree_eq_eq_zero_of_exists_eq_zero [Finite V] [Nontrivial V] {d : V → ℕ}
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

/-- Every finite tree has degree sum plus two equal to twice its number of vertices,
so a sequence that violates this identity is never realized. -/
theorem card_isTree_degree_eq_eq_zero_of_sum_ne [Fintype V] {d : V → ℕ}
    (hsum : (∑ v, d v) + 2 ≠ 2 * Fintype.card V) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} = 0 := by
  classical
  have : IsEmpty {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} := by
    refine ⟨fun T ↦ hsum ?_⟩
    have hd : d = fun v ↦ T.val.degree v :=
      funext fun v ↦ by rw [← T.property.2 v, ncard_neighborSet]
    have hpos := Fintype.card_pos_iff.mpr T.property.1.connected.nonempty
    rw [hd, T.property.1.sum_degrees_eq]
    omega
  exact Nat.card_of_isEmpty

/-- Complete degree-count formula on a finite type of size other than one: the count of trees
with degree sequence `d` is `Nat.multinomial Finset.univ (fun v ↦ d v - 1)` when every `d v ≥ 1`
and `(∑ v, d v) + 2 = 2 * Fintype.card V`, and `0` otherwise. -/
theorem card_isTree_degree_eq_eq_ite [Fintype V] (hV : Fintype.card V ≠ 1) (d : V → ℕ)
    [Decidable ((∀ v, 1 ≤ d v) ∧ (∑ v, d v) + 2 = 2 * Fintype.card V)] :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} =
      if (∀ v, 1 ≤ d v) ∧ (∑ v, d v) + 2 = 2 * Fintype.card V then
        Nat.multinomial Finset.univ fun v => d v - 1
      else 0 := by
  split_ifs with h
  · exact card_isTree_degree_eq_eq_multinomial d h.1 h.2
  · by_cases hd : ∀ v, 1 ≤ d v
    · exact card_isTree_degree_eq_eq_zero_of_sum_ne (fun hs ↦ h ⟨hd, hs⟩)
    · push Not at hd
      obtain ⟨v, hv⟩ := hd
      have hpos := Fintype.card_pos_iff.mpr (Nonempty.intro v)
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact card_isTree_degree_eq_eq_zero_of_exists_eq_zero ⟨v, by omega⟩

end SimpleGraph
