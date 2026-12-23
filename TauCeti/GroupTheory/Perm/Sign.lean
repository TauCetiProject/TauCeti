/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Sign of the permutation exchanging two coordinates

Transposition permutes the positions of a square matrix. Its sign contributes to determinants
of pairings in which the position `(i, j)` pairs with `(j, i)`.
-/

public section

namespace Equiv.Perm

/-- Swapping the two coordinates of a square has one transposition per unordered pair of
distinct elements. -/
@[simp]
theorem sign_prodComm (α : Type*) [Fintype α] [DecidableEq α] :
    sign (Equiv.prodComm α α) = (-1) ^ (Fintype.card α).choose 2 := by
  let σ : Perm (α × α) := Equiv.prodComm α α
  have hσ : σ ^ 2 = 1 := by
    rw [pow_two]
    exact Equiv.ext fun _ => rfl
  have hs : σ.supportFinset = Finset.univ.offDiag := by
    ext ⟨i, j⟩
    simp [σ, eq_comm]
  rw [sign_of_pow_two_eq_one hσ, card_fixedPoints, Nat.sub_sub_self σ.sum_cycleType_le,
    sum_cycleType, hs]
  rw [Finset.offDiag_card, Finset.card_univ, Nat.choose_two_right,
    Nat.mul_sub, mul_one]

end Equiv.Perm
