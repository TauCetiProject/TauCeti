/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite subsets as binary vectors

The characteristic function identifies the subsets of a finite type with the product of
two-element chains. This order isomorphism takes cardinality to coordinate sum, allowing
constructions on products of chains to be transported to the Boolean lattice.
-/

public section

open scoped BigOperators

namespace Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The order isomorphism sending a subset to its characteristic function with values in
`Fin 2`. Its inverse takes the coordinates equal to one. -/
def finTwoOrderIso : Finset α ≃o (α → Fin 2) where
  toFun s i := if i ∈ s then 1 else 0
  invFun x := univ.filter fun i ↦ x i = 1
  left_inv s := by ext i; simp
  right_inv x := by
    funext i
    have := (x i).isLt
    apply Fin.ext
    simp only [mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp [h]
    · simp only [Fin.val_zero]
      have : (x i : ℕ) ≠ 1 := fun he ↦ h (Fin.ext he)
      omega
  map_rel_iff' := by
    intro s t
    constructor
    · intro h i hi
      have := h i
      by_contra ht
      simp [hi, ht] at this
    · intro h i
      by_cases hi : i ∈ s
      · simp [hi, h hi]
      · simp [hi]

/-- The characteristic vector has a one exactly at the elements of the subset. -/
@[simp] theorem finTwoOrderIso_apply (s : Finset α) (i : α) :
    finTwoOrderIso s i = if i ∈ s then 1 else 0 :=
  (rfl)

/-- The inverse characteristic-vector map selects the coordinates equal to one. -/
@[simp] theorem finTwoOrderIso_symm_apply (x : α → Fin 2) :
    finTwoOrderIso.symm x = univ.filter fun i ↦ x i = 1 :=
  (rfl)

/-- The coordinate sum of a characteristic vector equals the cardinality of the subset. -/
theorem sum_finTwoOrderIso (s : Finset α) :
    ∑ i, (finTwoOrderIso s i : ℕ) = #s := by
  simp only [finTwoOrderIso_apply, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
  rw [← card_filter]
  simp

end Finset
