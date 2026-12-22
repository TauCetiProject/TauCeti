/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Sign.Basic

/-!
# Products and sums indexed by signs

A family indexed by `SignType` is equivalent to a triple in positive, zero and negative order.
A sum over signs can be written as the sum of those three entries.
-/

public section

namespace SignType

/-- A family indexed by signs is equivalent to a triple in positive, zero and negative order. -/
def piEquivProd (α : SignType → Type*) : (∀ s, α s) ≃ α 1 × α 0 × α (-1) where
  toFun a := (a .pos, a .zero, a .neg)
  invFun a
    | .pos => a.1
    | .zero => a.2.1
    | .neg => a.2.2
  left_inv a := by
    funext s
    cases s <;> rfl
  right_inv _ := rfl

/-- The forward equivalence lists the positive, zero and negative entries in that order. -/
@[simp]
theorem piEquivProd_apply (α : SignType → Type*) (a : ∀ s, α s) :
    piEquivProd α a = (a 1, a 0, a (-1)) := (rfl)

/-- The inverse equivalence sends the first entry to the positive coordinate. -/
@[simp]
theorem piEquivProd_symm_apply_pos (α : SignType → Type*) (a : α 1 × α 0 × α (-1)) :
    (piEquivProd α).symm a 1 = a.1 := (rfl)

/-- The inverse equivalence sends the middle entry to the zero coordinate. -/
@[simp]
theorem piEquivProd_symm_apply_zero (α : SignType → Type*) (a : α 1 × α 0 × α (-1)) :
    (piEquivProd α).symm a 0 = a.2.1 := (rfl)

/-- The inverse equivalence sends the last entry to the negative coordinate. -/
@[simp]
theorem piEquivProd_symm_apply_neg (α : SignType → Type*) (a : α 1 × α 0 × α (-1)) :
    (piEquivProd α).symm a (-1) = a.2.2 := (rfl)

/-- A sum over signs is the sum of its positive, zero and negative terms. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : SignType → M) :
    ∑ s, f s = f 1 + f 0 + f (-1) := by
  have h₀ : (0 : SignType) ∉ ({-1, 1} : Finset SignType) := by decide
  have h₁ : (-1 : SignType) ∉ ({1} : Finset SignType) := by decide
  rw [univ_eq, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_singleton]
  ac_rfl

end SignType
