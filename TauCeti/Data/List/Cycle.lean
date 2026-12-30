/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle

/-!
# Cycles

This file adds general API to Mathlib's cycles, the lists up to rotation: a cycle other than
`Cycle.nil` has a member (`Cycle.exists_mem_of_ne_nil`), and an equivalence of types induces an
equivalence of the types of cycles (`Equiv.cycleCongr`).
-/

public section

/-- A nonempty cycle has a member. -/
theorem Cycle.exists_mem_of_ne_nil {α : Type*} {s : Cycle α} (hs : s ≠ nil) : ∃ a, a ∈ s := by
  induction s using Quotient.inductionOn with
  | h l => exact List.exists_mem_of_ne_nil l fun h ↦ hs ((coe_eq_nil l).2 h)

namespace Equiv
variable {α β γ : Type*}

/-- An equivalence of types induces an equivalence of the types of cycles. -/
def cycleCongr (e : α ≃ β) : Cycle α ≃ Cycle β where
  toFun := Cycle.map e
  invFun := Cycle.map e.symm
  left_inv s := by
    induction s using Quotient.inductionOn with
    | h l => simp
  right_inv s := by
    induction s using Quotient.inductionOn with
    | h l => simp

@[simp]
theorem coe_cycleCongr (e : α ≃ β) : ⇑e.cycleCongr = Cycle.map e := (rfl)

@[simp]
theorem cycleCongr_symm (e : α ≃ β) : e.cycleCongr.symm = e.symm.cycleCongr := (rfl)

@[simp]
theorem cycleCongr_refl : (Equiv.refl α).cycleCongr = Equiv.refl (Cycle α) := by
  ext s
  induction s using Quotient.inductionOn with
  | h l => simp

@[simp]
theorem cycleCongr_trans (e : α ≃ β) (f : β ≃ γ) :
    e.cycleCongr.trans f.cycleCongr = (e.trans f).cycleCongr := by
  ext s
  induction s using Quotient.inductionOn with
  | h l => simp

end Equiv
