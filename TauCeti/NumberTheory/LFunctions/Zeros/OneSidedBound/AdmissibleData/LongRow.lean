/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetExcess
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ModOne
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# The long-row cost after the level saving

The logarithmic cost of a long row exceeds the expected prime sum. Across the theta-lift
chain, the lower endpoint of the level-prime window pays for this excess up to an error
linear in the row length and in the logarithm of the large cutoff.

The normalization follows `New.Data.mul_jetSize_sub_mainPrimeSum_sub_le` in
[`New/UpperBound/Size/ArchimedeanSize.lean` of grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open NumberField Real
open scoped BigOperators

namespace TauCeti.OneSidedBound.AdmissibleData

/-- For the weights and level prime of admissible data, the excess of the long-row jet costs
above the expected signed prime sum, less the level saving `a * log N`, is at most
`32 * a * log b`. Only the lower endpoint of the selected level window is used. -/
theorem mul_jetSize_sub_expectedPrimeSum_sub_level_le {P : Parameters} {C : NNReal} {x : ℕ}
    (D : AdmissibleData P C x) :
    let a := x * D.b
    let M := (D.p₀ : ℝ) * D.p₁
    let E := P.hostField (22 * D.e)
    let A := 𝔼 v : (ZMod (P.q₁ (22 * D.e)))ˣ,
      log (if v ∈ D.bPlaces then D.b else a / D.x₁ : ℕ)
    (2 : ℝ) ^ D.e * (jetSize (log (M / P.jetScale E)) a -
        a * (log a - A + (logDerivMean P.d 1 1).re)) - a * log D.N ≤ 32 * a * log D.b := by
  intro a M E A
  have hC := (P.max_le_constantBound C).trans (P.constantBound_le_log C D.constant_le)
  have hL : 2 ≤ log (D.b : ℝ) := (by norm_num : (2 : ℝ) ≤ 64).trans
    ((le_max_left _ _).trans hC)
  have hxlog : log (D.b : ℝ) ≤ x :=
    (le_self_pow₀ (by linarith : 1 ≤ log (D.b : ℝ)) (by decide : (100 : ℕ) ≠ 0)).trans
      D.log_b_pow_le
  have hxx₁ := (Nat.le_self_pow (by decide : (10 ^ 6 : ℕ) ≠ 0) x).trans D.pow_x_le_x₁
  have hxb := hxx₁.trans (Nat.le_of_dvd D.b_pos ((dvd_mul_left _ _).trans D.order_mul_dvd_b))
  have hd : P.d ≤ D.x₁ := by
    exact_mod_cast ((le_max_left (P.d : ℝ) (P.q₀ : ℝ)).trans
      ((le_max_right (64 : ℝ) _).trans hC)).trans
      (hxlog.trans (Nat.cast_le.mpr hxx₁))
  -- Replace `d` by the second cutoff so the stored divisibility bounds the discriminant.
  have hdisc := P.rootDiscr_mem_Icc (22 * D.e) E P.discr_baseField
  have hdisc_b : rootDiscr E ≤ (D.b : ℝ) := hdisc.2.trans (by
    exact_mod_cast (Nat.mul_le_mul_left (P.q₁ (22 * D.e)) hd).trans
      (Nat.le_of_dvd D.b_pos D.order_mul_dvd_b))
  have hdisc_pos := zero_lt_one.trans_le hdisc.1
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.prime_p₀.pos) (Nat.cast_pos.mpr D.prime_p₁.pos)
  have hM_b : M ≤ (D.b : ℝ) ^ 22 := calc
    _ ≤ (D.b : ℝ) ^ 11 * (D.b : ℝ) ^ 11 :=
      mul_le_mul (by exact_mod_cast D.p₀_mem.2) (by exact_mod_cast D.p₁_mem.2)
        (by positivity) (by positivity)
    _ = _ := (pow_add _ 11 11).symm
  have hπ : 1 ≤ (2 * π : ℝ) := by linarith [pi_gt_three]
  have hB : log (M * rootDiscr E / (2 * π)) ≤ 23 * log (D.b : ℝ) := by
    have hprod : M * rootDiscr E ≤ (D.b : ℝ) ^ 23 := by
      simpa only [pow_succ _ 22] using mul_le_mul hM_b hdisc_b hdisc_pos.le (by positivity)
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log
      (div_pos (mul_pos hM hdisc_pos) (zero_lt_one.trans_le hπ))
      ((div_le_self (mul_pos hM hdisc_pos).le hπ).trans hprod)
  have hlog_a : log (a : ℝ) ≤ 2 * log (D.b : ℝ) := by
    have h := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos D.x_pos D.b_pos) : 0 < (a : ℝ))
      (by rw [sq]; exact_mod_cast Nat.mul_le_mul_right D.b hxb : (a : ℝ) ≤ (D.b : ℝ) ^ 2)
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hscale : log (M / P.jetScale E) =
      log (M * rootDiscr E / (2 * π)) + 1 + (logDerivMean P.d 1 1).re := by
    have hd₂ : P.d ≠ 2 := by have := P.sixty_four_lt_d; omega
    rw [log_div hM.ne' (P.jetScale_pos E).ne', P.log_jetScale,
      log_div (mul_ne_zero hM.ne' hdisc_pos.ne') (by positivity), log_mul hM.ne' hdisc_pos.ne',
      P.jetLogCorrection_def, logDerivMean_modOne_at_one P.d hd₂,
      TauCeti.jacobiChar_eq_ringHomComp_quadraticChar]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    ring
  have hN := D.log_N_mem.1
  rw [ThetaLift.logLevelMin_def] at hN
  rw [hscale, jetSize_def]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using mul_jetSize_sub_mainPrimeSum_sub_le
    (a := a) (m := 2 ^ D.e) (D.chainLength_le_cutoff.trans (Nat.le_mul_of_pos_right _ D.b_pos))
    hL hlog_a hB hN

end TauCeti.OneSidedBound.AdmissibleData
