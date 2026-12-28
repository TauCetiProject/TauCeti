/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Order.Monoid.GapCount
import TauCeti.Order.SuccPred.IntervalSucc

/-!
# Integer-indexed sequences with spaced terms

A sequence `s : ℤ → α` in an ordered additive group whose consecutive terms are at least `δ > 0`
apart is strictly increasing, and, when `α` is Archimedean, tends to `±∞` at `±∞`. The intervals
`[f (s n), f (s n + δ))` are pairwise disjoint for every monotone `f`. If moreover `α` is linearly
ordered, the intervals `[s n, s (n + 1))` cover it.

## Main results

* `TauCeti.strictMono_of_add_le_succ`, `TauCeti.tendsto_atTop_of_add_le_succ`,
  `TauCeti.tendsto_atBot_of_add_le_succ`: a sequence with `s n + δ ≤ s (n + 1)`, `δ > 0`, is
  strictly increasing and unbounded in both directions.
* `TauCeti.pairwise_disjoint_Ico_comp_of_add_le_succ`: for such a sequence with `δ ≥ 0` and
  monotone `f`, the intervals `[f (s n), f (s n + δ))` are pairwise disjoint.
* `TauCeti.iUnion_Ico_eq_univ_of_add_le_succ`: for such a sequence with `δ > 0` in a linearly
  ordered Archimedean group, the intervals `[s n, s (n + 1))` cover the group.
-/

public section

open Filter Set

namespace TauCeti

variable {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] {s : ℤ → α} {δ : α}

/-- A sequence whose consecutive terms are at least `δ > 0` apart is strictly increasing. -/
theorem strictMono_of_add_le_succ (hδ : 0 < δ) (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) :
    StrictMono s :=
  strictMono_int_of_lt_succ fun n ↦ (lt_add_of_pos_right _ hδ).trans_le (hs n)

/-- A sequence whose consecutive terms are at least `δ` apart grows at least linearly:
`s n + N • δ ≤ s (n + N)`. -/
theorem add_nsmul_le_of_add_le_succ {α : Type*} [AddMonoid α] [Preorder α] [AddRightMono α]
    {s : ℤ → α} {δ : α} (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) (n : ℤ) (N : ℕ) :
    s n + N • δ ≤ s (n + N) := by
  simpa using add_nsmul_le_add_of_forall_add_le_succ (t := fun j : ℕ ↦ s (n + j)) (i := 0) (m := N)
    fun j _ _ ↦ by simpa [add_assoc] using hs (n + j)

/-- A sequence in an Archimedean group whose consecutive terms are at least `δ > 0` apart tends
to `∞` at `∞`. -/
theorem tendsto_atTop_of_add_le_succ [Archimedean α] (hδ : 0 < δ)
    (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) : Tendsto s atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (strictMono_of_add_le_succ hδ hs).monotone fun b ↦ ?_
  obtain ⟨N, hN⟩ := Archimedean.arch (b - s 0) hδ
  refine ⟨N, ?_⟩
  have h := add_nsmul_le_of_add_le_succ hs 0 N
  rw [zero_add] at h
  rw [sub_le_iff_le_add'] at hN
  exact hN.trans h

/-- A sequence in an Archimedean group whose consecutive terms are at least `δ > 0` apart tends
to `-∞` at `-∞`. -/
theorem tendsto_atBot_of_add_le_succ [Archimedean α] (hδ : 0 < δ)
    (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) : Tendsto s atBot atBot := by
  refine tendsto_atBot_atBot_of_monotone (strictMono_of_add_le_succ hδ hs).monotone fun b ↦ ?_
  obtain ⟨N, hN⟩ := Archimedean.arch (s 0 - b) hδ
  refine ⟨-N, ?_⟩
  have h := add_nsmul_le_of_add_le_succ hs (-N) N
  rw [neg_add_cancel] at h
  rw [sub_le_comm] at hN
  exact (le_sub_iff_add_le.2 h).trans hN

/-- If consecutive terms of `s` are at least `δ ≥ 0` apart and `f` is monotone, the intervals
`[f (s n), f (s n + δ))` are pairwise disjoint. -/
theorem pairwise_disjoint_Ico_comp_of_add_le_succ {β : Type*} [Preorder β] {f : α → β}
    (hf : Monotone f) (hδ : 0 ≤ δ) (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) :
    Pairwise (Function.onFun Disjoint fun n ↦ Ico (f (s n)) (f (s n + δ))) := by
  -- the `n`-th interval lies in `[f (s n), f (s (n + 1)))`
  have hsub (n : ℤ) : Ico (f (s n)) (f (s n + δ)) ⊆ Ico ((f ∘ s) n) ((f ∘ s) (Order.succ n)) := by
    rw [Order.succ_eq_add_one]
    exact Ico_subset_Ico_right (hf (hs n))
  have hmono : Monotone s :=
    monotone_int_of_le_succ fun n ↦ (le_add_of_nonneg_right hδ).trans (hs n)
  exact fun m n hmn ↦ ((hf.comp hmono).pairwise_disjoint_on_Ico_succ hmn).mono (hsub m) (hsub n)

/-- If consecutive terms of a sequence `s` in a linearly ordered Archimedean group are at least
`δ > 0` apart, the intervals `[s n, s (n + 1))` cover the group. -/
theorem iUnion_Ico_eq_univ_of_add_le_succ {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] [Archimedean α] {s : ℤ → α} {δ : α} (hδ : 0 < δ)
    (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) : ⋃ n, Ico (s n) (s (n + 1)) = univ := by
  have : Nontrivial α := ⟨0, δ, hδ.ne⟩
  simpa only [Order.succ_eq_add_one] using
    (strictMono_of_add_le_succ hδ hs).monotone.iUnion_Ico_map_succ_eq_univ
      (not_bddBelow_of_tendsto_atBot (tendsto_atBot_of_add_le_succ hδ hs))
      (not_bddAbove_of_tendsto_atTop (tendsto_atTop_of_add_le_succ hδ hs))

end TauCeti
