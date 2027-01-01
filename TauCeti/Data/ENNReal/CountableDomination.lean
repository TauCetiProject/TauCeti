/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# Domination of countably many finite functions with values in `ℝ≥0∞`

Countably many functions `a n` on a countable type, with finite values in `ℝ≥0∞`, are all
dominated by a single finite function, up to finite constants which depend on `n`.

## Main statements

* `ENNReal.exists_ne_top_forall_le_mul`: the common dominating function.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- Countably many finite functions `a n` on a countable type are all dominated by a single finite
function `w`, up to finite constants which depend on `n`. -/
theorem exists_ne_top_forall_le_mul {κ κ' : Type*} [Countable κ] [Countable κ']
    {a : κ' → κ → ℝ≥0∞} (ha : ∀ n k, a n k ≠ ∞) :
    ∃ w : κ → ℝ≥0∞, (∀ k, w k ≠ ∞) ∧ ∀ n, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ k, a n k ≤ C * w k := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat κ
  obtain ⟨e', he'⟩ := Countable.exists_injective_nat κ'
  -- `w k` bounds `a n k` for the finitely many `n` coded before `k`; for a given `n`, only
  -- finitely many `k` are left
  have hs (k : κ) : {n | e' n ≤ e k}.Finite := (Set.finite_Iic (e k)).preimage he'.injOn
  have ht (n : κ') : {k | e k ≤ e' n}.Finite := (Set.finite_Iic (e' n)).preimage he.injOn
  refine ⟨fun k ↦ 1 + ∑ n ∈ (hs k).toFinset, a n k,
    fun k ↦ add_ne_top.2 ⟨one_ne_top, sum_ne_top.2 fun n _ ↦ ha n k⟩,
    fun n ↦ ⟨1 + ∑ k ∈ (ht n).toFinset, a n k,
      add_ne_top.2 ⟨one_ne_top, sum_ne_top.2 fun k _ ↦ ha n k⟩, fun k ↦ ?_⟩⟩
  rcases le_total (e' n) (e k) with h | h
  · have hn : a n k ≤ ∑ m ∈ (hs k).toFinset, a m k :=
      Finset.single_le_sum (f := fun m ↦ a m k) (fun _ _ ↦ zero_le) ((hs k).mem_toFinset.2 h)
    exact (hn.trans le_add_self).trans (le_mul_of_one_le_left zero_le le_self_add)
  · have hk : a n k ≤ ∑ j ∈ (ht n).toFinset, a n j :=
      Finset.single_le_sum (fun _ _ ↦ zero_le) ((ht n).mem_toFinset.2 h)
    exact (hk.trans le_add_self).trans (le_mul_of_one_le_right zero_le le_self_add)

end ENNReal
