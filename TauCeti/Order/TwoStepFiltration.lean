/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Data.Int.Order.Basic

/-!
# The two-step filtration of an element

An element `a` of a bounded order gives the two-step filtration `⊥ ≤ a ≤ ⊤`, as a monotone map from
the integers: `⊥` in negative degrees, `a` in degree `0` and `⊤` in positive degrees. For a
subobject `A` of an object `X` this is the filtration `0 ⊆ A ⊆ X`.

## Main definitions

* `TauCeti.twoStepFiltration a`: the two-step filtration of `a`.

## Main results

* `TauCeti.monotone_twoStepFiltration`: the two-step filtration is monotone.
-/

public section

namespace TauCeti

variable {α : Type*}

/-- The two-step filtration `⊥ ≤ a ≤ ⊤` of an element `a`, indexed by the integers: `⊥` for `p < 0`,
`a` for `p = 0` and `⊤` for `p > 0`. -/
def twoStepFiltration [LE α] [BoundedOrder α] (a : α) (p : ℤ) : α :=
  if p < 0 then ⊥ else if p = 0 then a else ⊤

section LE

variable [LE α] [BoundedOrder α] (a : α)

/-- The value of the two-step filtration, by cases on the sign of the degree. -/
theorem twoStepFiltration_def (p : ℤ) :
    twoStepFiltration a p = if p < 0 then ⊥ else if p = 0 then a else ⊤ := (rfl)

/-- The two-step filtration is `⊥` in negative degrees. -/
@[simp]
theorem twoStepFiltration_of_neg {p : ℤ} (hp : p < 0) : twoStepFiltration a p = ⊥ := by
  simp [twoStepFiltration_def, hp]

/-- The two-step filtration of `a` is `a` in degree `0`. -/
@[simp]
theorem twoStepFiltration_zero : twoStepFiltration a 0 = a := by
  simp [twoStepFiltration_def]

/-- The two-step filtration is `⊤` in positive degrees. -/
@[simp]
theorem twoStepFiltration_of_pos {p : ℤ} (hp : 0 < p) : twoStepFiltration a p = ⊤ := by
  simp [twoStepFiltration_def, hp.not_gt, hp.ne']

end LE

/-- The two-step filtration is monotone. -/
theorem monotone_twoStepFiltration [Preorder α] [BoundedOrder α] (a : α) :
    Monotone (twoStepFiltration a) := by
  intro p p' h
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · simp [hp]
  · rcases h.lt_or_eq with h | rfl
    · simp [h]
    · exact le_rfl
  · simp [hp, lt_of_lt_of_le hp h]

end TauCeti
