/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Functions on four indices as quadruples

`TauCeti.finFourArrowEquiv` extends `finTwoArrowEquiv` to four coordinates. The inverse
respects pointwise negation and identifies the product order with the pointwise order.
-/

public section

namespace TauCeti

/-- Read a function on `Fin 4` as a quadruple in increasing index order. -/
def finFourArrowEquiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α :=
  (Fin.consEquiv (fun _ : Fin 4 => α)).symm.trans <|
    (Equiv.refl α).prodCongr <| (Fin.consEquiv (fun _ : Fin 3 => α)).symm.trans
      ((Equiv.refl α).prodCongr (finTwoArrowEquiv α))

variable {α : Type*}

/-- The entries of the quadruple are the four function values. -/
@[simp] theorem finFourArrowEquiv_apply (f : Fin 4 → α) :
    finFourArrowEquiv α f = (f 0, f 1, f 2, f 3) := (rfl)

/-- Expand the inverse as a vector. The simp rules below evaluate individual coordinates
without expanding a vector at a variable index. -/
theorem finFourArrowEquiv_symm_apply (x : α × α × α × α) :
    (finFourArrowEquiv α).symm x = ![x.1, x.2.1, x.2.2.1, x.2.2.2] :=
  (finFourArrowEquiv α).symm_apply_eq.mpr (by simp)

@[simp] theorem finFourArrowEquiv_symm_apply_zero (x : α × α × α × α) :
    (finFourArrowEquiv α).symm x 0 = x.1 := (rfl)

@[simp] theorem finFourArrowEquiv_symm_apply_one (x : α × α × α × α) :
    (finFourArrowEquiv α).symm x 1 = x.2.1 := (rfl)

@[simp] theorem finFourArrowEquiv_symm_apply_two (x : α × α × α × α) :
    (finFourArrowEquiv α).symm x 2 = x.2.2.1 := (rfl)

@[simp] theorem finFourArrowEquiv_symm_apply_three (x : α × α × α × α) :
    (finFourArrowEquiv α).symm x 3 = x.2.2.2 := (rfl)

/-- The zero quadruple represents the zero function. -/
@[simp] theorem finFourArrowEquiv_symm_zero [Zero α] :
    (finFourArrowEquiv α).symm 0 = 0 := by
  apply (finFourArrowEquiv α).symm_apply_eq.mpr
  simp [Prod.zero_eq_mk]

/-- Negating a quadruple negates the corresponding function. -/
@[simp] theorem finFourArrowEquiv_symm_neg [Neg α] (x : α × α × α × α) :
    (finFourArrowEquiv α).symm (-x) = -(finFourArrowEquiv α).symm x := by
  apply (finFourArrowEquiv α).symm_apply_eq.mpr
  obtain ⟨a, b, c, d⟩ := x
  simp

/-- The order on quadruples agrees with the pointwise order on functions. -/
@[simp] theorem finFourArrowEquiv_symm_le_symm [LE α] {x y : α × α × α × α} :
    (finFourArrowEquiv α).symm x ≤ (finFourArrowEquiv α).symm y ↔ x ≤ y := by
  rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [Prod.le_def]

end TauCeti
