/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Dynamics.HittingTime

import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Examples: inverses of clocks

The inverse `T s = inf {t | s < A t}` of three continuous nondecreasing clocks `A` on `[0, ∞)`.

* For the clock `A t = 2 t` it is `T s = s / 2`.
* The clock `A t = min t 1` stops at time `1`, and `T s = s` for `s < 1` but `T s = ∞` for `1 ≤ s`.
  The non-strict inverse `inf {t | s ≤ A t}` has the value `1` at `s = 1`.
* The clock `A t = min t 1 + (t - 2)⁺` keeps the value `1` on `[1, 2]`. Its inverse is `T s = s` for
  `s < 1` and `T s = s + 1` for `1 ≤ s`, so it jumps over this interval. In particular
  `T (A t) = 2 ≠ t` for `1 ≤ t < 2`.
-/

public section

open Function Set
open scoped NNReal

namespace TauCeti.Examples.InverseClock

/-- The inverse of the clock `t ↦ 2 t` is `s ↦ s / 2`. -/
theorem hittingAfter_two_mul (s : ℝ≥0) :
    hittingAfter (fun t : ℝ≥0 ↦ 2 * t) (Ioi s) 0 = (s / 2 : ℝ≥0) :=
  hittingAfter_eq_coe_of_forall_mem_iff zero_le fun t _ ↦ by
    rw [mem_Ioi, div_lt_iff₀' two_pos]

/-- Before the level `1`, the inverse of the clock `t ↦ min t 1` is the identity. -/
theorem hittingAfter_min_one_of_lt {s : ℝ≥0} (hs : s < 1) :
    hittingAfter (fun t : ℝ≥0 ↦ min t 1) (Ioi s) 0 = s :=
  hittingAfter_eq_coe_of_forall_mem_iff zero_le fun t _ ↦ by simp [hs]

/-- The clock `t ↦ min t 1` never exceeds a level `s ≥ 1`, so its inverse is infinite there. -/
theorem hittingAfter_min_one_of_le {s : ℝ≥0} (hs : 1 ≤ s) :
    hittingAfter (fun t : ℝ≥0 ↦ min t 1) (Ioi s) 0 = ⊤ :=
  hittingAfter_eq_top_iff.2 fun t _ ↦ notMem_Ioi.2 ((min_le_right t 1).trans hs)

/-- The non-strict inverse `inf {t | s ≤ A t}` of the clock `t ↦ min t 1` is `1` at `s = 1`, where
the strict one is infinite. -/
theorem hittingAfter_min_one_Ici_one :
    hittingAfter (fun t : ℝ≥0 ↦ min t 1) (Ici 1) 0 = (1 : ℝ≥0) :=
  le_antisymm (hittingAfter_le_of_mem zero_le (by simp))
    (le_hittingAfter fun _ _ ht ↦ WithTop.coe_le_coe.2 (by simpa using ht))

/-- The clock `t ↦ min t 1 + (t - 2)⁺`, which keeps the value `1` on `[1, 2]`. -/
def plateauClock (t : ℝ≥0) : ℝ≥0 := min t 1 + (t - 2)

/-- The plateau clock has the value `1` on `[1, 2]`. -/
theorem plateauClock_eq_one {t : ℝ≥0} (h1 : 1 ≤ t) (h2 : t ≤ 2) : plateauClock t = 1 := by
  simp [plateauClock, h1, tsub_eq_zero_of_le h2]

/-- Below the value `1` of the plateau, the inverse of the plateau clock is the identity. -/
theorem hittingAfter_plateauClock_of_lt {s : ℝ≥0} (hs : s < 1) :
    hittingAfter plateauClock (Ioi s) 0 = s := by
  refine hittingAfter_eq_coe_of_forall_mem_iff zero_le fun t _ ↦ ?_
  rcases le_total t 1 with ht | ht
  · simp [plateauClock, ht, tsub_eq_zero_of_le (ht.trans one_le_two)]
  · refine iff_of_true ?_ (hs.trans_le ht)
    exact hs.trans_le (by simp [plateauClock, ht])

/-- From the value `1` of the plateau on, the inverse of the plateau clock is `s ↦ s + 1`: it jumps
over the plateau `[1, 2]`. -/
theorem hittingAfter_plateauClock_of_le {s : ℝ≥0} (hs : 1 ≤ s) :
    hittingAfter plateauClock (Ioi s) 0 = (s + 1 : ℝ≥0) := by
  refine hittingAfter_eq_coe_of_forall_mem_iff zero_le fun t _ ↦ ?_
  have h2 : (2 : ℝ≥0) ≤ s + 1 := one_add_one_eq_two.symm.le.trans (by gcongr)
  rcases le_total t 2 with ht | ht
  · refine iff_of_false (notMem_Ioi.2 (le_trans ?_ hs)) (ht.trans h2).not_gt
    simp [plateauClock, tsub_eq_zero_of_le ht]
  · obtain ⟨d, rfl⟩ := exists_add_of_le ht
    have h1 : (1 : ℝ≥0) ≤ 2 + d := one_le_two.trans ht
    rw [mem_Ioi, plateauClock, min_eq_right h1, add_tsub_cancel_left,
      show (2 : ℝ≥0) + d = 1 + d + 1 by ring, add_lt_add_iff_right]

/-- On the plateau `[1, 2]` the inverse of the plateau clock does not return the time `t` but the
right endpoint `2`. -/
theorem hittingAfter_plateauClock_apply {t : ℝ≥0} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    hittingAfter plateauClock (Ioi (plateauClock t)) 0 = (2 : ℝ≥0) := by
  rw [plateauClock_eq_one h1 h2, hittingAfter_plateauClock_of_le le_rfl, one_add_one_eq_two]

end TauCeti.Examples.InverseClock
