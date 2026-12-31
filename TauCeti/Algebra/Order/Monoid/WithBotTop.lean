/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.WithBotTop

/-!
# Addition after adjoining both endpoints

If `ι` has an addition or a zero, then so does `WithBotTop ι = WithBot (WithTop ι)`, and the
coercion preserves them. For `ι = ℤ` this gives the extended integers `EInt`, where adding an
integer is invertible and so preserves suprema.

## Main results

* `WithBotTop.coe_add`, `WithBotTop.coe_zero`: the coercion to `WithBotTop ι` preserves sums and
  zero.
* `WithBotTop.add_coe_neg_cancel_right`: adding an integer can be undone.
* `WithBotTop.iSup_add_coe`: adding an integer preserves suprema of extended integers.
-/

public section

namespace WithBotTop

/-- The coercion `ι → WithBotTop ι` preserves sums. -/
@[simp]
theorem coe_add {ι : Type*} [Add ι] (a b : ι) : ((a + b : ι) : WithBotTop ι) = a + b := (rfl)

/-- The coercion `ι → WithBotTop ι` preserves zero. -/
@[simp]
theorem coe_zero {ι : Type*} [Zero ι] : ((0 : ι) : WithBotTop ι) = 0 := (rfl)

/-- Adding an integer to an extended integer and subtracting it again. -/
theorem add_coe_neg_cancel_right (e : EInt) (n : ℤ) :
    e + (n : EInt) + ((-n : ℤ) : EInt) = e := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

/-- Adding an integer preserves suprema of extended integers. -/
theorem iSup_add_coe {ι : Sort*} (e : ι → EInt) (n : ℤ) :
    (⨆ i, e i) + (n : EInt) = ⨆ i, (e i + (n : EInt)) := by
  -- Adding `n` is left adjoint to adding `-n`.
  have h : GaloisConnection (fun a : EInt ↦ a + (n : EInt)) (fun a ↦ a + ((-n : ℤ) : EInt)) := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← add_coe_neg_cancel_right a n]
      exact add_le_add_left h _
    · have hb := add_coe_neg_cancel_right b (-n)
      rw [neg_neg] at hb
      rw [← hb]
      exact add_le_add_left h _
  exact h.l_iSup

end WithBotTop
