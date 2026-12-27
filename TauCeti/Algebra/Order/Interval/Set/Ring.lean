/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Nat.Cast.Order.Ring
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Intervals in a linearly ordered ring

In a linearly ordered ring, `(x - a)(x - b) ≤ 0` exactly when `x` lies in the unordered closed
interval `Set.uIcc a b` (`TauCeti.sub_mul_sub_nonpos_iff_mem_uIcc`). This is the form of
Mathlib's `sub_mul_sub_nonpos_iff` that needs no comparison between `a` and `b`.

`Monotone.sub_mul_sub_pos_of_mem_Ioo_of_ne` gives a positive product for points in distinct
open cells of a monotone subdivision.

The `i`-th of `n` adjacent panels `[a + i h, a + (i + 1) h]` of width `h` lies in
`[a, a + n h]` (`TauCeti.Icc_add_mul_subset_Icc_add_mul`); for `h < 0` the panel is empty.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {a b x : R}

/-- `(x - a)(x - b) ≤ 0` exactly when `x` lies between `a` and `b`, in either order. -/
theorem sub_mul_sub_nonpos_iff_mem_uIcc : (x - a) * (x - b) ≤ 0 ↔ x ∈ Set.uIcc a b := by
  rw [mul_nonpos_iff, Set.mem_uIcc, sub_nonneg, sub_nonpos, sub_nonpos, sub_nonneg,
    and_comm (a := x ≤ a)]

/-- The `i`-th of `n` adjacent panels of width `h` starting at `a` lies in `[a, a + n h]`.
No sign condition on `h` is needed: for `h < 0` the panel is empty. -/
theorem Icc_add_mul_subset_Icc_add_mul {h : R} {i n : ℕ} (hi : i < n) :
    Set.Icc (a + i * h) (a + (i + 1) * h) ⊆ Set.Icc a (a + n * h) := by
  rcases lt_or_ge h 0 with hh | hh
  · have hlt : a + (i + 1) * h < a + i * h := by
      rw [add_one_mul, ← add_assoc]
      exact add_lt_of_neg_right _ hh
    rw [Set.Icc_eq_empty hlt.not_ge]
    exact Set.empty_subset _
  have hi' : (i : R) + 1 ≤ n := by exact_mod_cast hi
  exact Set.Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg i.cast_nonneg hh))
    (add_le_add_right (mul_le_mul_of_nonneg_right hi' hh) a)

end TauCeti

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For points `t` and `c` in distinct open cells of a monotone subdivision, the differences
from `t` to the left endpoint of the cell containing `c` and to `c` have positive product. -/
theorem Monotone.sub_mul_sub_pos_of_mem_Ioo_of_ne {n : ℕ} {x : Fin (n + 1) → R} (hx : Monotone x)
    {i k : Fin n} {t c : R} (ht : t ∈ Set.Ioo (x i.castSucc) (x i.succ))
    (hc : c ∈ Set.Ioo (x k.castSucc) (x k.succ)) (hki : k ≠ i) :
    0 < (t - x k.castSucc) * (t - c) := by
  rw [sub_mul_sub_pos_iff t hc.1.le]
  rcases lt_or_gt_of_ne hki with hk | hk
  · exact Or.inr (hx.lt_of_lt_succ_of_castSucc_lt hk hc.2 ht.1)
  · exact Or.inl (ht.2.trans_le (hx (Fin.succ_le_castSucc_iff.mpr hk)))
