/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
import TauCeti.Order.Partition.Finpartition

/-!
# Set partitions with prescribed block sizes

Mathlib defines `Multiset.bell m`, for a multiset `m` of natural numbers, by a product of binomial
coefficients, with the closed form `Multiset.bell_eq`:
`n! / (∏_{j ∈ m} j! · ∏_{j ≠ 0} (m.count j)!)`, where `n = m.sum`. This file proves that this number
counts set partitions: if all elements of `m` are positive and their sum is `#s`, then the
partitions of the finite set `s` whose multiset of block sizes is `m` number `Multiset.bell m`.

The block that contains a fixed element of `s` has some size `a ∈ m`. It is chosen in
`(#s - 1).choose (a - 1)` ways, and the other blocks form a partition of its complement with block
sizes `m.erase a`. Mathlib's `Nat.bell_eq_sum_erase` is the same recursion for `Multiset.bell`.

## Main results

* `Finpartition.card_filter_map_card_parts_eq_bell`: the number of partitions of a finite set with
  prescribed block sizes is `Multiset.bell`.

## References

* Louis Comtet, *Advanced Combinatorics*, revised and enlarged edition, Reidel, 1974, §3.3,
  Theorem 3.3A, [3d]–[3e], p. 134.
* Charalambos A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002,
  Definition 11.2, (11.2), p. 412.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α]

/-- The partitions of `s` with block sizes `m` in which `B` is the block of `b` are as many as the
partitions of `s \ B` with block sizes `m.erase #B`. -/
private theorem card_filter_part_eq {s B : Finset α} {b : α} (hB : B ⊆ s) (hb : b ∈ B)
    {m : Multiset ℕ} (hm : #B ∈ m) :
    #{P : Finpartition s | P.parts.val.map card = m ∧ P.part b = B} =
      #{P : Finpartition (s \ B) | P.parts.val.map card = m.erase #B} := by
  simp only [card_filter]
  rw [← sum_filter_mem_parts_erase (a := s) (ne_empty_of_mem hb) disjoint_sdiff
    (union_sdiff_of_subset hB) fun t => if t.val.map card = m.erase #B then 1 else 0, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  by_cases hP : B ∈ P.parts
  · have : P.parts.val.map card = #B ::ₘ (P.parts.erase B).val.map card := by
      rw [erase_val, ← Multiset.map_cons, Multiset.cons_erase (mem_def.1 hP)]
    have hiff (t : Multiset ℕ) : #B ::ₘ t = m ↔ t = m.erase #B :=
      ⟨by rintro rfl; simp, by rintro rfl; exact Multiset.cons_erase hm⟩
    simp only [P.part_eq_of_mem hP hb, and_true, ite_eq_left hP, this, hiff]
  · rw [ite_eq_right hP, ite_eq_right]
    rintro ⟨-, rfl⟩
    exact hP (P.part_mem.2 (hB hb))

/-- **Set partitions with prescribed block sizes** (Comtet, Theorem 3.3A, [3d]–[3e];
Charalambides, (11.2)): if `m` is a multiset of positive integers with sum `#s`, then the number of
partitions of the finite set `s` whose multiset of block sizes is `m` is `Multiset.bell m`. For
`s = ∅` and `m = 0` this counts the empty partition. -/
theorem card_filter_map_card_parts_eq_bell (s : Finset α) (m : Multiset ℕ)
    (hm : m.sum = #s) (h0 : 0 ∉ m) :
    #{P : Finpartition s | P.parts.val.map card = m} = m.bell := by
  induction s using Finset.strongInduction generalizing m with | H s ih =>
  obtain rfl | ⟨b, hb⟩ := s.eq_empty_or_nonempty
  · obtain rfl : m = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => h0 <|
      Multiset.sum_eq_zero_iff.1 (hm.trans card_empty) a ha ▸ ha
    have hP (P : Finpartition (∅ : Finset α)) : P.parts = ∅ := parts_eq_empty_iff.2 rfl
    simp only [hP, empty_val, Multiset.map_zero, filter_true, Multiset.bell_zero]
    exact Fintype.card_unique (α := Finpartition (⊥ : Finset α))
  obtain ⟨n, hn⟩ : ∃ n, #s = n + 1 := Nat.exists_eq_succ_of_ne_zero (card_ne_zero_of_mem hb)
  have hbell : m.bell = ∑ a ∈ m.toFinset, n.choose (a - 1) * (m.erase a).bell :=
    Nat.bell_eq_sum_erase
      ⟨m, fun hi => Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hi h0), hm.trans hn⟩
  rw [hbell, card_eq_sum_card_fiberwise (t := m.toFinset) (f := fun P => #(P.part b))]
  swap
  · rintro P hP
    rw [mem_coe, mem_filter] at hP
    simpa [← hP.2] using ⟨_, P.part_mem.2 hb, rfl⟩
  refine sum_congr rfl fun a ha => ?_
  rw [Multiset.mem_toFinset] at ha
  have ha0 : 1 ≤ a := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem ha h0)
  rw [filter_filter, card_eq_sum_card_fiberwise (t := {B ∈ s.powersetCard a | {b} ⊆ B})
    (f := fun P => P.part b)]
  swap
  · rintro P hP
    rw [mem_coe, mem_filter] at hP
    simp [hP.2.2, hb]
  have hcount : #{B ∈ s.powersetCard a | {b} ⊆ B} = n.choose (a - 1) := by
    rw [card_filter_powersetCard_subset _ _ _ (by simpa) (by simpa), card_singleton, hn,
      Nat.add_sub_cancel]
  rw [← hcount, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨⟨hBs, rfl⟩, hbB⟩ := by simpa using hB
  rw [filter_filter, ← ih (s \ B) (sdiff_ssubset hBs ⟨b, hbB⟩) (m.erase #B) ?_
    fun h => h0 (Multiset.mem_of_mem_erase h), ← card_filter_part_eq hBs hbB ha]
  · congr 1
    grind
  · have := Multiset.sum_erase ha
    rw [card_sdiff_of_subset hBs]
    lia

end Finpartition
