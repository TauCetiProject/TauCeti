/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Integer-indexed sequences with spaced terms

A sequence `s : ℤ → α` in an ordered additive group whose consecutive terms are at least `δ > 0`
apart is strictly increasing, and, when `α` is Archimedean, tends to `±∞` at `±∞`. The intervals
`[f (s n), f (s n + δ))` are pairwise disjoint for every monotone `f`.

## Main results

* `TauCeti.strictMono_of_add_le_succ`, `TauCeti.tendsto_atTop_of_add_le_succ`,
  `TauCeti.tendsto_atBot_of_add_le_succ`: a sequence with `s n + δ ≤ s (n + 1)`, `δ > 0`, is
  strictly increasing and unbounded in both directions.
* `TauCeti.tendsto_sub_nsmul_atBot`: the backward progression `a - k • δ`, `δ > 0`, tends to `-∞`
  as `k : ℕ` tends to `∞`.
* `TauCeti.pairwise_disjoint_Ico_comp_of_add_le_succ`: for such a sequence with `δ ≥ 0` and
  monotone `f`, the intervals `[f (s n), f (s n + δ))` are pairwise disjoint.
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
theorem add_nsmul_le_of_add_le_succ (hs : ∀ n : ℤ, s n + δ ≤ s (n + 1)) (n : ℤ) (N : ℕ) :
    s n + N • δ ≤ s (n + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ, ← add_assoc]
    exact (add_le_add_left ih δ).trans (hs (n + N))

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

/-- In an Archimedean group, the backward progression `a - k • δ` with `δ > 0` tends to `-∞`. -/
theorem tendsto_sub_nsmul_atBot [Archimedean α] (hδ : 0 < δ) (a : α) :
    Tendsto (fun k : ℕ ↦ a - k • δ) atTop atBot := by
  have h := tendsto_atBot_of_add_le_succ (s := fun n : ℤ ↦ a + n • δ) hδ
    fun n ↦ by rw [add_one_zsmul, add_assoc]
  simpa [Function.comp_def, sub_eq_add_neg] using
    h.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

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

end TauCeti
