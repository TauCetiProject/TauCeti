/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Finset.Powerset

/-!
# Averaging over partitions into blocks of equal size

Let `m` divide the number of elements of a finite set `s`, and give every subset `B` of `s` a weight
`w B`. In a uniformly random partition of `s` into blocks of `m` elements each block is a uniformly
random `m`-element subset, so the expected total weight of the blocks is `#s / m` times the average
weight of an `m`-element subset. Hence some partition has at most this total weight.

With the indicator of a property as weight, this gives a union bound: if fewer than
`(#s).choose m / (#s / m)` of the `m`-element subsets of `s` have a property, then `s` has a
partition into blocks of `m` elements, none of which has it.

The proof does not use a measure on partitions. It removes one block after the other: by double
counting, the average weight of the `m`-element subsets of `s \ B`, averaged over the block `B`, is
the average weight of the `m`-element subsets of `s`.

## Main results

* `Finpartition.exists_forall_card_eq_sum_mul_choose_le`: a partition into blocks of `m` elements
  whose total weight is at most the expected one.
* `Finpartition.exists_forall_card_eq_and_not`: a partition into blocks of `m` elements avoiding a
  property that few `m`-element subsets have.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α} {m : ℕ}

/-- Adding a block `B` of `m` elements to a partition of `s \ B` into such blocks adds the weight of
`B` to the total weight. -/
private theorem exists_forall_card_eq_sum_eq_add {M : Type*} [AddCommMonoid M] (hm : m ≠ 0)
    (w : Finset α → M) {B : Finset α} (hB : B ∈ s.powersetCard m) (P : Finpartition (s \ B))
    (hP : ∀ C ∈ P.parts, #C = m) :
    ∃ Q : Finpartition s, (∀ C ∈ Q.parts, #C = m) ∧
      ∑ C ∈ Q.parts, w C = w B + ∑ C ∈ P.parts, w C := by
  obtain ⟨hBs, hBm⟩ := mem_powersetCard.1 hB
  have hB0 : B ≠ ⊥ := by rintro rfl; exact hm (by simpa using hBm.symm)
  have hBP : B ∉ P.parts := fun h ↦
    hB0 (disjoint_self.1 (disjoint_of_subset_left (P.le h) sdiff_disjoint))
  refine ⟨P.extend hB0 sdiff_disjoint (sdiff_union_of_subset hBs), ?_, ?_⟩
  · simpa only [extend_parts, forall_mem_insert] using ⟨hBm, hP⟩
  · rw [extend_parts, sum_insert hBP]

section Weight

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The averaging argument, by induction on the number `n` of blocks. -/
private theorem exists_forall_card_eq_sum_mul_choose_le_aux (hm : m ≠ 0) (w : Finset α → R)
    (n : ℕ) (hs : #s = n * m) :
    ∃ P : Finpartition s, (∀ B ∈ P.parts, #B = m) ∧
      (∑ B ∈ P.parts, w B) * (#s).choose m ≤ n * ∑ B ∈ s.powersetCard m, w B := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = ∅ := card_eq_zero.1 (by rw [hs, zero_mul])
    exact ⟨Finpartition.empty _, by simp, by simp⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- a single block
      have hsm : #s = m := by simpa using hs
      have hne : s ≠ ∅ := fun h ↦ hm (by rw [← hsm, h, card_empty])
      exact ⟨indiscrete hne, by simp [hsm], by simp [← hsm]⟩
    -- choose a good partition of the complement of every possible block
    have hsdiff : ∀ B ∈ s.powersetCard m, #(s \ B) = n * m := fun B hB ↦
      card_sdiff_of_mem_powersetCard (by rw [hs, add_one_mul, Nat.add_comm]) hB
    choose! P hPcard hPw using fun B hB ↦ ih (hsdiff B hB)
    -- `a` counts the choices of a second block, disjoint from a given one
    set a := (n * m).choose m
    have ha : (0 : R) < a := by
      exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left m hn)
    have hsum : ∑ B ∈ s.powersetCard m, (w B + ∑ C ∈ (P B).parts, w C) * a ≤
        a * ((n + 1 : ℕ) * ∑ B ∈ s.powersetCard m, w B) :=
      calc ∑ B ∈ s.powersetCard m, (w B + ∑ C ∈ (P B).parts, w C) * a
          ≤ ∑ B ∈ s.powersetCard m, (w B * a + n * ∑ C ∈ (s \ B).powersetCard m, w C) :=
            sum_le_sum fun B hB ↦ by
              rw [add_mul]
              exact add_le_add le_rfl (by simpa only [hsdiff B hB] using hPw B hB)
        _ = a * ((n + 1 : ℕ) * ∑ B ∈ s.powersetCard m, w B) := by
            rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_powersetCard_sum_powersetCard_sdiff, hs,
              add_one_mul, Nat.add_sub_cancel, nsmul_eq_mul]
            push_cast
            ring
    -- a block for which the total weight is least has at most the average total weight
    have hne : (s.powersetCard m).Nonempty :=
      powersetCard_nonempty.2 (hs ▸ Nat.le_mul_of_pos_left m n.succ_pos)
    obtain ⟨B, hB, hmin⟩ := exists_min_image _ (fun B ↦ w B + ∑ C ∈ (P B).parts, w C) hne
    obtain ⟨Q, hQ, hQw⟩ := exists_forall_card_eq_sum_eq_add hm w hB (P B) (hPcard B hB)
    refine ⟨Q, hQ, hQw ▸ le_of_mul_le_mul_left ?_ ha⟩
    calc a * ((w B + ∑ C ∈ (P B).parts, w C) * (#s).choose m)
        = #(s.powersetCard m) • ((w B + ∑ C ∈ (P B).parts, w C) * a) := by
          rw [card_powersetCard, nsmul_eq_mul]
          ring
      _ ≤ ∑ B ∈ s.powersetCard m, (w B + ∑ C ∈ (P B).parts, w C) * a :=
          card_nsmul_le_sum _ _ _ fun C hC ↦ mul_le_mul_of_nonneg_right (hmin C hC) ha.le
      _ ≤ _ := hsum

/-- **Averaging over partitions into equal blocks.** If `m` divides `#s`, then for every weight `w`
on subsets, `s` has a partition into blocks of `m` elements whose total weight is at most `#s / m`
times the average weight of an `m`-element subset of `s`. The inequality is multiplied by the number
`(#s).choose m` of these subsets. -/
theorem exists_forall_card_eq_sum_mul_choose_le (h : m ∣ #s) (w : Finset α → R) :
    ∃ P : Finpartition s, (∀ B ∈ P.parts, #B = m) ∧
      (∑ B ∈ P.parts, w B) * (#s).choose m ≤ (#s / m : ℕ) * ∑ B ∈ s.powersetCard m, w B := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : s = ∅ := card_eq_zero.1 (zero_dvd_iff.1 h)
    exact ⟨Finpartition.empty _, by simp, by simp⟩
  · exact exists_forall_card_eq_sum_mul_choose_le_aux hm w _ (Nat.div_mul_cancel h).symm

end Weight

/-- **The union bound for partitions into equal blocks.** Let `m` divide `#s`. If the number of
`m`-element subsets of `s` with the property `p`, times the number `#s / m` of blocks, is less than
the number of all `m`-element subsets, then `s` has a partition into blocks of `m` elements, none of
which has the property `p`. -/
theorem exists_forall_card_eq_and_not (h : m ∣ #s) (p : Finset α → Prop) [DecidablePred p]
    (hp : #s / m * #((s.powersetCard m).filter p) < (#s).choose m) :
    ∃ P : Finpartition s, ∀ B ∈ P.parts, #B = m ∧ ¬ p B := by
  obtain ⟨P, hP, hw⟩ := exists_forall_card_eq_sum_mul_choose_le h fun B ↦ if p B then 1 else 0
  refine ⟨P, fun B hB ↦ ⟨hP B hB, fun hpB ↦ hp.not_ge ?_⟩⟩
  simp only [sum_boole, Nat.cast_id] at hw
  exact (Nat.le_mul_of_pos_left _ (card_pos.2 ⟨B, mem_filter.2 ⟨hB, hpB⟩⟩)).trans hw

end Finpartition
