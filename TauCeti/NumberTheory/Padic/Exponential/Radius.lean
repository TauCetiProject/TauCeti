/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic

/-!
# The p-adic exponential radius

This file defines `Nat.padicExpRadius` and proves `Nat.padicExpRadius_pos` and
`Nat.padicExpRadius_lt_one` using the order theory of `Real.rpow`.
It uses `Nat.Prime.odd_of_ne_two` to prove `Nat.inv_lt_padicExpRadius_iff`,
the criterion for the inverse of a prime to lie strictly below the radius.

See Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, Chapter IV, §1.
-/

public section

namespace Nat

/-- The real number `p ^ (−1 / (p − 1))`, the radius of the exponential disc when `p`
is prime. -/
noncomputable def padicExpRadius (p : ℕ) : ℝ := (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)

/-- The radius `Nat.padicExpRadius` at `2` is the inverse of `2`. -/
@[simp] theorem padicExpRadius_two : padicExpRadius 2 = (2 : ℝ)⁻¹ := by
  norm_num [padicExpRadius, Real.rpow_neg_one]

/-- The radius `p.padicExpRadius` is positive for positive `p`. -/
theorem padicExpRadius_pos (p : ℕ) (hp : 0 < p) : 0 < p.padicExpRadius := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  exact Real.rpow_pos_of_pos hp' _

/-- The radius `p.padicExpRadius` is strictly less than one for `p > 1`. -/
theorem padicExpRadius_lt_one (p : ℕ) (hp : 1 < p) : p.padicExpRadius < 1 := by
  have hp' : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp
  have hsub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  have hexp : -(p - 1 : ℝ)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hsub)
  exact Real.rpow_lt_one_of_one_lt_of_neg hp' hexp

/-- For prime `p`, the inverse of `p` is strictly below `p.padicExpRadius` exactly
when `p` is odd. -/
@[simp] theorem inv_lt_padicExpRadius_iff {p : ℕ} (hp : p.Prime) :
    (p : ℝ)⁻¹ < p.padicExpRadius ↔ Odd p := by
  have hp' : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hsub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  have hpow : (p : ℝ)⁻¹ < p.padicExpRadius ↔ -(1 : ℝ) < -(p - 1 : ℝ)⁻¹ := by
    rw [padicExpRadius, ← Real.rpow_neg_one (p : ℝ)]
    exact Real.rpow_lt_rpow_left_iff hp'
  have hsub_lt : 1 < (p : ℝ) - 1 ↔ 2 < p := by
    rw [lt_sub_iff_add_lt]
    norm_num only [one_add_one_eq_two, Nat.ofNat_lt_cast]
  have hodd : 2 < p ↔ Odd p := by
    refine ⟨fun h ↦ hp.odd_of_ne_two (ne_of_gt h), ?_⟩
    intro h
    have hle : 2 ≤ p := hp.two_le
    lia
  exact hpow.trans (neg_lt_neg_iff.trans ((inv_lt_one₀ hsub).trans (hsub_lt.trans hodd)))

end Nat
