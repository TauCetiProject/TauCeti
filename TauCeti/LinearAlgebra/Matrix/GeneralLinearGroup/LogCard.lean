/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Logarithmic size of products of matrix groups

Bounding invertible matrices by all matrices turns the logarithm of the order of a product of
finite general linear groups into a sum of logarithms of coefficient-ring sizes.
-/

public section

open scoped BigOperators

namespace Matrix.GeneralLinearGroup

/-- For a common matrix index type `n`, the log order of a product of general linear groups
is at most `|n|²` times the sum of the log sizes of their coefficient rings. -/
theorem log_natCard_pi_le {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {R : ι → Type*} [∀ i, Semiring (R i)] [∀ i, Finite (R i)] :
    Real.log (Nat.card (∀ i, GL n (R i))) ≤
      (Fintype.card n : ℝ) ^ 2 * ∑ i, Real.log (Nat.card (R i)) := by
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := Nat.card_le_card_of_injective (fun g : GL n (R i) ↦ (g : Matrix n n (R i)))
    Units.val_injective
  rw [Matrix.card_matrix, Nat.card_eq_fintype_card (α := n), ← sq] at h
  calc
    _ ≤ Real.log ((Nat.card (R i) : ℝ) ^ (Fintype.card n ^ 2)) :=
      Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast h)
    _ = _ := by rw [Real.log_pow, Nat.cast_pow]

end Matrix.GeneralLinearGroup
