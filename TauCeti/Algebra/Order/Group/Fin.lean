/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.SuccPred.Fin
import TauCeti.Algebra.BigOperators.Fin

/-!
# Antitone tuples in ordered groups

If an antitone tuple `a : Fin (n + 1) → M` in a linearly ordered group drops by more than `n • c` in
total, then it drops by more than `c` between two adjacent positions. So the step function with the
value `c` before this drop and `0` after it can be subtracted from `a` without destroying
antitonicity.

## Main results

* `Antitone.exists_antitone_sub_indicator_Iio`: a step function can be split off an antitone tuple
  with a large total drop.
-/

public section

/-- If an antitone tuple `a` of length `n + 1` drops by more than `n • c` in total, then for some
position `i` the tuple stays antitone when `c` is subtracted from its entries before `i + 1`. -/
theorem Antitone.exists_antitone_sub_indicator_Iio {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {n : ℕ} {a : Fin (n + 1) → M} (ha : Antitone a) {c : M}
    (h : n • c < a 0 - a (Fin.last n)) :
    ∃ i : Fin n, Antitone (a - (Set.Iio i.succ).indicator fun _ ↦ c) := by
  -- The drops between adjacent positions add up to the total drop, so one of them exceeds `c`.
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), c < a i.castSucc - a i.succ :=
    Finset.exists_lt_of_sum_lt (by
      rwa [Fin.sum_univ_castSucc_sub_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin])
  refine ⟨i, Fin.antitone_iff_succ_le.2 fun j ↦ ?_⟩
  have hj := ha j.castSucc_le_succ
  simp only [Pi.sub_apply, Set.indicator_apply, Set.mem_Iio, Fin.succ_lt_succ_iff,
    Fin.castSucc_lt_succ_iff]
  obtain hji | rfl | hij := lt_trichotomy j i
  · simpa [hji, hji.le] using hj
  · simpa using (lt_sub_comm.1 hi).le
  · simpa [hij.not_gt, hij.not_ge] using hj
