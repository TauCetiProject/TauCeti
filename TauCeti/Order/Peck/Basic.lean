/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Preorder.Chain

/-!
# Peck orders

`TauCeti.IsPeck` combines rank symmetry, rank unimodality, and the strong Sperner property for a
finite `GradeOrder` with a specified total rank. The rank numbers count the fibers of `grade ℕ`.
The two-element chain `Finset (Fin 1)` gives a witness in `TauCeti.isPeck_finset_fin_one`.
-/

public section

open Finset Order
open scoped BigOperators

namespace TauCeti

/-- In a finset, the fiber of `grade ℕ` over `i` is the family of `i`-element subsets. -/
lemma finset_grade_fiber (α : Type*) [Fintype α] (i : ℕ) :
    ({x : Finset α | grade ℕ x = i} : Finset (Finset α)) = (univ : Finset α).powersetCard i := by
  ext x
  rw [mem_filter_univ, mem_powersetCard_univ, Finset.grade_eq]

/-- A finite `ℕ`-graded preorder is Peck of total rank `R` if all grades are at most `R`, some
 element has grade `R`, the rank numbers are symmetric and unimodal, and for each `k ≤ R + 1` a
 family containing no chain of more than `k` elements is at most as large as the `k` largest levels
 together. -/
structure IsPeck (α : Type*) [Preorder α] [Fintype α] [GradeOrder ℕ α] (R : ℕ) : Prop where
  /-- All elements have grade at most `R`. -/
  grade_le (x : α) : grade ℕ x ≤ R
  /-- Some element has grade `R`. -/
  exists_grade_eq : ∃ x : α, grade ℕ x = R
  /-- The levels `R - i` and `i` have equal cardinalities when `i ≤ R`. -/
  rank_symmetric {i : ℕ} (hi : i ≤ R) :
    #{x : α | grade ℕ x = R - i} = #{x : α | grade ℕ x = i}
  /-- The rank numbers are nondecreasing up to `R / 2`; symmetry gives the other half. -/
  rank_unimodal : MonotoneOn (fun i ↦ #{x : α | grade ℕ x = i}) (Set.Iic (R / 2))
  /-- If every chain in `s` has at most `k` elements, then `s` is no larger than the union of the
  `k` largest levels, whose sizes are listed from the middle outwards. -/
  card_le_sum_of_forall_isChain {s : Finset α} {k : ℕ} (hk : k ≤ R + 1)
    (hs : ∀ t ⊆ s, IsChain (· ≤ ·) (t : Set α) → #t ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2}

/-- The two-element chain `Finset (Fin 1)` is Peck of total rank `1` under inclusion. -/
theorem isPeck_finset_fin_one : IsPeck (Finset (Fin 1)) 1 := by
  have hlevel {i : ℕ} (hi : i ≤ 1) : #{x : Finset (Fin 1) | grade ℕ x = i} = 1 := by
    rw [finset_grade_fiber,  card_powersetCard, card_univ, Fintype.card_fin]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact Nat.choose_zero_right 1
    · exact Nat.choose_one_right 1
  refine ⟨?_, ⟨univ, by simp [Finset.grade_eq]⟩, ?_, ?_, ?_⟩
  · intro x
    simpa only [Finset.grade_eq, Fintype.card_fin] using x.card_le_univ
  · intro i hi
    rw [hlevel (Nat.sub_le ..), hlevel hi]
  · intro i _ j hj hij
    have hj' : j ≤ 1 / 2 := hj
    have heq : i = j := by omega
    exact heq ▸ le_rfl
  · intro s k _ hs
    have hchain : IsChain (· ≤ ·) (s : Set (Finset (Fin 1))) := by
      intro a _ b _ _
      rcases a.eq_empty_or_nonempty with rfl | ha
      · exact .inl (empty_subset b)
      · exact .inr (ha.eq_univ ▸ subset_univ b)
    calc
      #s ≤ k := hs s Subset.rfl hchain
      _ = _ := by
        rw [sum_const_nat fun j _ ↦ hlevel (by omega), mul_one, Nat.card_Icc, Nat.add_sub_cancel]

end TauCeti
