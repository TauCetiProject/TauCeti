/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.WithBotTop

/-!
# Addition after adjoining both endpoints

If `ι` has an addition or a zero, then so does `WithBotTop ι = WithBot (WithTop ι)`, and the
coercion preserves them. If `ι` is a group, then adding an element of `ι` is invertible on
`WithBotTop ι`, and so preserves suprema. For `ι = ℤ` this applies to the extended integers `EInt`.

## Main results

* `WithBotTop.coe_add`, `WithBotTop.coe_zero`: the coercion to `WithBotTop ι` preserves sums and
  zero.
* `WithBotTop.coe_withTop_coe`: it is the composite of the coercions `ι → WithTop ι` and
  `WithTop ι → WithBotTop ι`.
* `WithBotTop.add_coe_neg_cancel_right`: adding an element of a group `ι` can be undone.
* `WithBotTop.iSup_add_coe`: adding an element of an ordered group `ι` preserves suprema in
  `WithBotTop ι`.
-/

public section

namespace WithBotTop

/-- The coercion `ι → WithBotTop ι` preserves sums. -/
@[simp]
theorem coe_add {ι : Type*} [Add ι] (a b : ι) : ((a + b : ι) : WithBotTop ι) = a + b := (rfl)

/-- The coercion `ι → WithBotTop ι` preserves zero. -/
@[simp]
theorem coe_zero {ι : Type*} [Zero ι] : ((0 : ι) : WithBotTop ι) = 0 := (rfl)

/-- The coercion `ι → WithTop ι` followed by the coercion to `WithBotTop ι = WithBot (WithTop ι)` is
the coercion `ι → WithBotTop ι`. -/
@[simp]
theorem coe_withTop_coe {ι : Type*} (a : ι) :
    (((a : WithTop ι) : WithBot (WithTop ι)) : WithBotTop ι) = (a : WithBotTop ι) := (rfl)

/-- Adding an element of the group `ι` to an element of `WithBotTop ι` and subtracting it again. -/
theorem add_coe_neg_cancel_right {ι : Type*} [AddGroup ι] (e : WithBotTop ι) (n : ι) :
    e + (n : WithBotTop ι) + ((-n : ι) : WithBotTop ι) = e := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

/-- Adding an element of the ordered group `ι` preserves suprema in `WithBotTop ι`. -/
theorem iSup_add_coe {ι : Type*} {κ : Sort*} [AddGroup ι] [ConditionallyCompleteLattice ι]
    [AddRightMono ι] (e : κ → WithBotTop ι) (n : ι) :
    (⨆ i, e i) + (n : WithBotTop ι) = ⨆ i, (e i + (n : WithBotTop ι)) := by
  -- Adding `n` is left adjoint to adding `-n`.
  have h : GaloisConnection (fun a : WithBotTop ι ↦ a + (n : WithBotTop ι))
      (fun a ↦ a + ((-n : ι) : WithBotTop ι)) := by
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
