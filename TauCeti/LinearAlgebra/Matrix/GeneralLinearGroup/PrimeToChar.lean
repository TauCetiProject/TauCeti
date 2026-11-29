/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import TauCeti.Algebra.BigOperators.Field

/-!
# The prime-to-characteristic factor of the order of a general linear group

The squared prime-to-characteristic part of the order of `GLᵣ(𝔽_q)`, divided by its order,
is `q^r` times the density of invertible matrices. This is the common numerator when
normalizing squared character degrees given by product formulas.
-/

public section

open Finset

namespace TauCeti

/-- Squaring the prime-to-characteristic part of the order of `GLᵣ(𝔽_q)` and dividing by the
full order gives `q^r` times the invertible-matrix density. -/
theorem sq_prod_range_pow_sub_one_div_card_GL (R K : Type*) [Field R] [CharZero R]
    [Field K] [Fintype K] (r : ℕ) :
    let q : R := Fintype.card K
    (∏ i ∈ range r, (q ^ (i + 1) - 1)) ^ 2 / (Nat.card (GL (Fin r) K) : R) =
      q ^ r * qPochhammer q⁻¹ q⁻¹ r := by
  dsimp only
  set q : R := (Fintype.card K : R)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq₀ : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast (i : ℕ) : ((Fintype.card K ^ (i + 1) - 1 : ℕ) : R) = q ^ (i + 1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_pow, Nat.cast_one]
  have hcard : (Nat.card (GL (Fin r) K) : R) =
      q ^ r.choose 2 * ∏ i ∈ range r, (q ^ (i + 1) - 1) := by
    rw [natCard_GL_fin, Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    exact congrArg (q ^ r.choose 2 * ·) (prod_congr rfl fun i _ ↦ hcast i)
  have hprod : (∏ i ∈ range r, (q ^ (i + 1) - 1)) =
      q ^ (r.choose 2 + r) * qPochhammer q⁻¹ q⁻¹ r := by
    rw [prod_pow_sub_one hq₀ (range r) (· + 1), sum_add_distrib, sum_range_id,
      ← Nat.choose_two_right, sum_const_nat (fun _ _ ↦ rfl), card_range, mul_one, qPochhammer_self]
    simp only [inv_pow]
  have hprod₀ : (∏ i ∈ range r, (q ^ (i + 1) - 1)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [← hcast]
    exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (one_lt_pow₀ hq (Nat.succ_ne_zero i))).ne'
  rw [hcard, sq, mul_comm (q ^ r.choose 2), mul_div_mul_left _ _ hprod₀, hprod, pow_add,
    mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hq₀)]

end TauCeti
