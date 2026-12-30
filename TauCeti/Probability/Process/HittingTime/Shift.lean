/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime

import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Hitting times and time shifts

A path that is observed only from time `r` on hits a set after time `a` exactly when the original
path hits it after time `a + r`, and the two hitting times differ by `r`. The time axis is a
conditionally complete lattice with a compatible commutative and cancellative addition in which
every `t ≥ s` is `s` plus something, such as `ℕ`, `ℤ`, `ℝ≥0` or `ℝ`. Nothing is assumed about the
path or the set, and the hitting times may be infinite.

## Main results

* `Function.hittingAfter_add`: the hitting time after `a + r` is `r` plus the hitting time after `a`
  of the path shifted by `r`.
* `Function.hittingAfter_eq_hittingAfter_shift_add`: if `r ≥ 0` and the hitting time after `a` is at
  least `a + r`, it is `r` plus the hitting time after `a` of the path shifted by `r`.
* `Function.hittingAfter_shift_ne_top_and_apply_mem_iff`: in this case one path hits `A` after `a`,
  and is at a point of `B` at its hitting time, exactly when the other does and is.
-/

public section

namespace Function

variable {ι α : Type*} [ConditionallyCompleteLattice ι] [AddCommMonoid ι]
  [IsOrderedCancelAddMonoid ι] [ExistsAddOfLE ι]

/-- The hitting time of `A` after time `a + r` is `r` plus the hitting time of `A` after time `a` by
the path shifted by `r`. Both sides are `⊤` when the path does not hit `A` after time `a + r`. -/
theorem hittingAfter_add (f : ι → α) (A : Set α) (a r : ι) :
    hittingAfter f A (a + r) = hittingAfter (fun t ↦ f (t + r)) A a + r := by
  refine le_antisymm ?_ (le_hittingAfter fun s hs hsA ↦ ?_)
  · cases h : hittingAfter f A (a + r) with
    | top =>
      rw [hittingAfter_eq_top_iff] at h
      rw [hittingAfter_eq_top_iff.2 fun t ht ↦ h (t + r) (add_le_add_left ht r), WithTop.top_add]
    | coe y =>
      obtain ⟨d, rfl⟩ := exists_add_of_le
        (WithTop.coe_le_coe.1 ((start_le_hittingAfter f A (a + r)).trans_eq h))
      rw [add_right_comm, WithTop.coe_add]
      refine add_le_add_left (le_hittingAfter fun t ht htA ↦ WithTop.coe_le_coe.2 ?_) _
      have := h.symm.trans_le (hittingAfter_le_of_mem (add_le_add_left ht r) htA)
      rwa [WithTop.coe_le_coe, add_right_comm, add_le_add_iff_right] at this
  · obtain ⟨d, rfl⟩ := exists_add_of_le hs
    rw [add_right_comm, WithTop.coe_add]
    rw [add_right_comm, add_le_add_iff_right] at hs
    exact add_le_add_left (hittingAfter_le_of_mem hs (by rwa [add_right_comm])) _

/-- If a path hits `A` after time `a` no earlier than at time `a + r`, where `r ≥ 0`, then this
hitting time is `r` plus the hitting time of `A` after time `a` by the path shifted by `r`. -/
theorem hittingAfter_eq_hittingAfter_shift_add {f : ι → α} {A : Set α} {a r : ι} (hr : 0 ≤ r)
    (h : ((a + r : ι) : WithTop ι) ≤ hittingAfter f A a) :
    hittingAfter f A a = hittingAfter (fun t ↦ f (t + r)) A a + r := by
  rw [← hittingAfter_add, hittingAfter_eq_of_le_hittingAfter (le_add_of_nonneg_right hr) h]

/-- If a path hits `A` after time `a` no earlier than at time `a + r`, where `r ≥ 0`, then the path
shifted by `r` hits `A` after time `a`, and is at a point of `B` at its hitting time, exactly when
the original path does and is. If the original path never hits `A`, neither does the shifted one. -/
theorem hittingAfter_shift_ne_top_and_apply_mem_iff {f : ι → α} {A B : Set α} {a r : ι}
    (hr : 0 ≤ r) (h : ((a + r : ι) : WithTop ι) ≤ hittingAfter f A a) :
    (hittingAfter (fun t ↦ f (t + r)) A a ≠ ⊤ ∧
        f ((hittingAfter (fun t ↦ f (t + r)) A a).untopA + r) ∈ B) ↔
      hittingAfter f A a ≠ ⊤ ∧ f (hittingAfter f A a).untopA ∈ B := by
  rw [hittingAfter_eq_hittingAfter_shift_add hr h]
  cases hittingAfter (fun t ↦ f (t + r)) A a with
  | top => simp
  | coe u =>
    rw [← WithTop.coe_add]
    simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, true_and,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

end Function
