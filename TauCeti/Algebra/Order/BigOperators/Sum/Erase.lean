/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs

/-!
# Absolute values of sums after merging two indices

Take a finite sum of absolute values over the indices other than `t`, and add the value at `t` to
the value at another index `t'`. The sum of absolute values over these remaining indices, before
merging, exceeds the one after merging by at most the absolute value at `t`; the index `t` itself
is excluded from both sums.

If values over `s` sum to zero and are bounded in absolute value by `c` away from one index, then
every one of them, the value at that index included, is at most `(#s - 1) • c` in absolute value.

## Main results

* `Finset.sum_abs_erase_le_sum_abs_erase_merge_add_abs`:
  `∑_{a ≠ t} |v a| ≤ ∑_{a ≠ t} |v a + [a = t'] v t| + |v t|`.
* `Finset.abs_le_card_sub_one_nsmul_of_sum_eq_zero`: if `∑_{a ∈ s} f a = 0` and `|f a| ≤ c` for
  `a ≠ i₀`, then `|f a| ≤ (#s - 1) • c` for every `a ∈ s`.
-/

public section

namespace Finset

/-- Merging the value at `t` into the value at another index `t'` costs `|v t|` once: the sum of
absolute values over the remaining indices is at most that of the merged values plus `|v t|`. -/
theorem sum_abs_erase_le_sum_abs_erase_merge_add_abs {ι R : Type*} [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] [DecidableEq ι] {A : Finset ι} {t t' : ι}
    (ht'A' : t' ∈ A.erase t) (v : ι → R) :
    ∑ a ∈ A.erase t, |v a| ≤
      ∑ a ∈ A.erase t, |v a + if a = t' then v t else 0| + |v t| := by
  have hpt (a : ι) : |v a| ≤ |v a + if a = t' then v t else 0| + if a = t' then |v t| else 0 := by
    split_ifs with h
    · subst h
      simpa using abs_sub (v a + v t) (v t)
    · simp
  calc ∑ a ∈ A.erase t, |v a|
      ≤ ∑ a ∈ A.erase t, (|v a + if a = t' then v t else 0| + if a = t' then |v t| else 0) :=
        sum_le_sum fun a _ => hpt a
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq']
      simp [ht'A']


/-- If values `f i` over a finite set `s` sum to zero and `|f i| ≤ c` at every index of `s` other
than `i₀`, then `|f i| ≤ (#s - 1) • c` at every index of `s`, including `i₀` when it lies in `s`. -/
theorem abs_le_card_sub_one_nsmul_of_sum_eq_zero {ι R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {s : Finset ι} {f : ι → R} {c : R} {i₀ : ι}
    (hsum : ∑ i ∈ s, f i = 0) (h : ∀ i ∈ s, i ≠ i₀ → |f i| ≤ c) {i : ι} (hi : i ∈ s) :
    |f i| ≤ (#s - 1) • c := by
  classical
  by_cases hii : i = i₀
  · -- `f i₀` is minus the sum of the other values.
    subst hii
    have hf : f i = -∑ j ∈ s.erase i, f j := by
      rw [← add_sum_erase s f hi] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    rw [hf, abs_neg, ← card_erase_of_mem hi]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_card_nsmul _ _ _ fun j hj ↦ h j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
  · have hfi : |f i| ≤ c := h i hi hii
    rcases Nat.lt_or_ge 1 #s with hs | hs
    · -- `#s - 1 ≥ 1` and `c ≥ |f i| ≥ 0`.
      calc |f i| ≤ c := hfi
        _ = 1 • c := (one_nsmul c).symm
        _ ≤ (#s - 1) • c := nsmul_le_nsmul_left ((abs_nonneg _).trans hfi) (by omega)
    · -- `s = {i}`, so `f i = 0`.
      have hsi : s = {i} :=
        eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj ↦ card_le_one.1 hs j hj i hi⟩
      rw [hsi, sum_singleton] at hsum
      simp [hsum, hsi]

end Finset
