/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LargeArgument
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Hermite

/-!
# Terminating expansions of Weber's functions

At the Hermite parameters of DLMF 12.7.2–12.7.3, the large-argument expansions
[DLMF 12.9.1–12.9.2](https://dlmf.nist.gov/12.9#i) are exact for every nonzero complex
argument. The coefficients vanish once `2s > n`, but this alone would still allow a
remainder smaller than every inverse power. The normalized recurrence rules it out for
`U`, and the Hermite formulas transfer the identity to `V` by a quarter turn.
-/

public section

open Complex
open scoped Nat Real

namespace TauCeti

private theorem sum_eq_one_of_lt_two {n N : ℕ} (hn : n < 2) (hN : 0 < N) (z : ℂ) :
    (∑ s ∈ Finset.range N, (z ^ (2 * s))⁻¹ •
      ((-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (-(n : ℂ)) / (s ! * 2 ^ s))) = 1 := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
  · simp
  · intro s _ hs
    rw [ascPochhammer_eval_neg_natCast_of_lt (by omega)]
    simp

private theorem parabolicCylinderU_normalized_eq_sum_smul
    {z : ℂ} (hz : z ≠ 0) {n N : ℕ} (h : n < 2 * N) :
    cexp (z ^ 2 / 4) * z ^ (-(n : ℂ)) * parabolicCylinderU (-n - 1 / 2) z =
      ∑ s ∈ Finset.range N, (z ^ (2 * s))⁻¹ •
        ((-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (-(n : ℂ)) / (s ! * 2 ^ s)) := by
  induction n using Nat.twoStepInduction generalizing N with
  | zero =>
    rw [sum_eq_one_of_lt_two (by decide) (by omega), Nat.cast_zero, neg_zero, cpow_zero,
      mul_one, zero_sub, ← neg_div, parabolicCylinderU_neg_one_half,
      exp_sq_div_four_mul_exp_neg_sq_div_four]
  | one =>
    rw [sum_eq_one_of_lt_two (by decide) (by omega), Nat.cast_one, cpow_neg_one,
      show (-1 - 1 / 2 : ℂ) = -3 / 2 by norm_num, parabolicCylinderU_neg_three_halves,
      mul_assoc, inv_mul_cancel_left₀ hz, exp_sq_div_four_mul_exp_neg_sq_div_four]
  | more n ih ih' =>
    obtain _ | N := N
    · omega
    let a : ℂ := -↑(n + 2) - 1 / 2
    have hu := parabolicCylinderU_normalized_recurrence a hz
    have hs := parabolicCylinderU_sum_recurrence a z N
    have h₁ : a + 1 = -↑(n + 1) - 1 / 2 := by dsimp [a]; push_cast; ring
    have h₂ : a + 2 = -↑n - 1 / 2 := by dsimp [a]; push_cast; ring
    rw [h₁, h₂] at hu hs
    dsimp only [a] at hu hs
    simp only [sub_add_cancel, add_sub_cancel] at hu hs
    rw [hu, hs, ih (N := N) (by omega), ih' (N := N + 1) (by omega)]

/-- At `a = −n − 1/2` the normalized expansion DLMF 12.9.1 is exact as soon as the
sum includes the term of index `⌊n/2⌋`. -/
theorem parabolicCylinderU_normalized_neg_natCast_sub_one_half_eq_sum
    {z : ℂ} (hz : z ≠ 0) {n N : ℕ} (h : n < 2 * N) :
    cexp (z ^ 2 / 4) * z ^ (-(n : ℂ)) * parabolicCylinderU (-n - 1 / 2) z =
      ∑ s ∈ Finset.range N,
        (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (-(n : ℂ)) / (s ! * (2 * z ^ 2) ^ s) := by
  rw [parabolicCylinderU_normalized_eq_sum_smul hz h]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [smul_eq_mul, mul_pow, pow_mul, div_eq_mul_inv, mul_inv]
  ring

/-- At `a = n + 1/2` the normalized expansion DLMF 12.9.2 is exact as soon as the
sum includes the term of index `⌊n/2⌋`. -/
theorem parabolicCylinderV_normalized_natCast_add_one_half_eq_sum
    {z : ℂ} (hz : z ≠ 0) {n N : ℕ} (h : n < 2 * N) :
    √(π / 2) * cexp (-z ^ 2 / 4) * z ^ (-(n : ℂ)) * parabolicCylinderV (n + 1 / 2) z =
      ∑ s ∈ Finset.range N,
        (ascPochhammer ℂ (2 * s)).eval (-(n : ℂ)) / (s ! * (2 * z ^ 2) ^ s) := by
  have hu := parabolicCylinderU_normalized_neg_natCast_sub_one_half_eq_sum
    (mul_ne_zero I_ne_zero hz) h
  have hpow : (I * z) ^ (-(n : ℂ)) = (-I) ^ n * z ^ (-(n : ℂ)) := by
    simp only [cpow_neg, cpow_natCast, mul_pow, mul_inv, ← inv_pow, inv_I]
  have hsq : (I * z) ^ 2 = -z ^ 2 := by rw [mul_pow, I_sq, neg_one_mul]
  refine Eq.trans ?_ (hu.trans ?_)
  · rw [parabolicCylinderV_natCast_add_one_half, parabolicCylinderU_neg_natCast_sub_one_half,
      hpow, hsq, neg_neg]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_two, ofReal_div, ofReal_div]
    field_simp
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsq, mul_neg, neg_pow (2 * z ^ 2), mul_left_comm (↑s ! : ℂ)]
    exact mul_div_mul_left _ _ (by simp)

end TauCeti
