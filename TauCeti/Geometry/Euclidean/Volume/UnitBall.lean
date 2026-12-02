/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The volume `ω_k` of the unit ball of `ℝ ^ k`

This file defines `ω_k = TauCeti.unitBallVolume k`, the volume of the unit ball of
`EuclideanSpace ℝ (Fin k)`, and expresses the volume of every ball of radius `r` in a
`k`-dimensional real inner product space as `ω_k r ^ k`
(`TauCeti.volume_ball_eq_unitBallVolume_mul`, `TauCeti.volume_closedBall_eq_unitBallVolume_mul`).
It records `ω_1 = 2` and `ω_2 = π` (`TauCeti.unitBallVolume_one`, `TauCeti.unitBallVolume_two`),
and that a disc of radius `r ≥ 0` in the plane has area `r ^ 2 π`
(`EuclideanSpace.volume_ball_fin_two_eq_ofReal`).
The duplication formula for `Real.Gamma` evaluates the factorial-weighted real volume
(`TauCeti.factorial_mul_unitBallVolume_toReal_eq`).
The constant `ω_k` normalizes the `k`-dimensional densities of a measure.
-/

public section

noncomputable section

open Metric MeasureTheory Module
open scoped ENNReal

namespace TauCeti

/-- `ω_k`, the volume of the unit ball of `ℝ ^ k` (that is, of `EuclideanSpace ℝ (Fin k)`). The
volume of a ball of radius `r > 0` in a `k`-dimensional real inner product space is `ω_k r ^ k`
(`TauCeti.volume_ball_eq_unitBallVolume_mul`). -/
def unitBallVolume (k : ℕ) : ℝ≥0∞ :=
  volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)

theorem unitBallVolume_def (k : ℕ) :
    unitBallVolume k = volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  (rfl)

theorem unitBallVolume_pos (k : ℕ) : 0 < unitBallVolume k :=
  measure_ball_pos _ _ one_pos

theorem unitBallVolume_ne_zero (k : ℕ) : unitBallVolume k ≠ 0 :=
  (unitBallVolume_pos k).ne'

theorem unitBallVolume_ne_top (k : ℕ) : unitBallVolume k ≠ ∞ :=
  measure_ball_lt_top.ne

/-- The volume `ω_k ρ ^ k` of a ball of radius `ρ > 0` in `ℝ ^ k` is nonzero. -/
theorem unitBallVolume_mul_ofReal_pow_ne_zero (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    unitBallVolume k * ENNReal.ofReal ρ ^ k ≠ 0 :=
  mul_ne_zero (unitBallVolume_ne_zero k) (pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ).ne')

/-- The volume `ω_k ρ ^ k` of a ball of radius `ρ` in `ℝ ^ k` is finite. -/
theorem unitBallVolume_mul_ofReal_pow_ne_top (k : ℕ) (ρ : ℝ) :
    unitBallVolume k * ENNReal.ofReal ρ ^ k ≠ ∞ :=
  ENNReal.mul_ne_top (unitBallVolume_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unit ball of a real inner product space of dimension `k` has volume `ω_k`. -/
theorem volume_ball_zero_one_eq_unitBallVolume :
    volume (ball (0 : E) 1) = unitBallVolume (finrank ℝ E) :=
  volume_ball_eq_of_finrank_eq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 0 0 1

/-- A closed ball of radius `r ≥ 0` in a real inner product space of dimension `k` has volume
`ω_k r ^ k`. -/
theorem volume_closedBall_eq_unitBallVolume_mul (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = unitBallVolume (finrank ℝ E) * ENNReal.ofReal r ^ finrank ℝ E := by
  rw [Measure.addHaar_closedBall _ x hr, volume_ball_zero_one_eq_unitBallVolume,
    ENNReal.ofReal_pow hr, mul_comm]

/-- An open ball of radius `r > 0` in a real inner product space of dimension `k` has volume
`ω_k r ^ k`. -/
theorem volume_ball_eq_unitBallVolume_mul (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = unitBallVolume (finrank ℝ E) * ENNReal.ofReal r ^ finrank ℝ E := by
  rw [Measure.addHaar_ball_of_pos _ x hr, volume_ball_zero_one_eq_unitBallVolume,
    ENNReal.ofReal_pow hr.le, mul_comm]

end InnerProductSpace

/-- `ω_1 = 2`: the unit ball of `ℝ` is an interval of length `2`. -/
@[simp]
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have h := volume_ball_eq_unitBallVolume_mul (0 : ℝ) one_pos
  simp only [Real.volume_ball, Module.finrank_self, ENNReal.ofReal_one, one_pow, mul_one] at h
  rw [← h, ENNReal.ofReal_ofNat]

/-- `ω_2 = π`: the unit disc has area `π`. -/
@[simp]
theorem unitBallVolume_two : unitBallVolume 2 = ENNReal.ofReal Real.pi := by
  rw [unitBallVolume_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
    one_mul]

/-- The real volume `κ_n` of the `n`-dimensional unit ball is `π ^ (n / 2) / Γ(n / 2 + 1)`.
This holds for every natural number `n`. -/
theorem unitBallVolume_toReal_eq (n : ℕ) :
    (unitBallVolume n).toReal = Real.sqrt Real.pi ^ n / Real.Gamma (n / 2 + 1) := by
  simpa only [unitBallVolume_def, MeasureTheory.measureReal_def, finrank_euclideanSpace,
    Fintype.card_fin, Real.pow_sqrt_eq_rpow Real.pi_pos.le] using
    (volume_real_unitBall (V := EuclideanSpace ℝ (Fin n)))

/-- The factorial-weighted unit ball volume `n! κ_n` equals
`(2 √π)^n Γ((n + 1) / 2) / √π` for every natural number `n`, by the Gamma duplication formula.
See Schneider–Weil, p. 171. -/
theorem factorial_mul_unitBallVolume_toReal_eq (n : ℕ) :
    (n.factorial : ℝ) * (unitBallVolume n).toReal =
      (2 * Real.sqrt Real.pi) ^ n * Real.Gamma ((n + 1) / 2) / Real.sqrt Real.pi := by
  have hdouble : 2 * (((n : ℝ) + 1) / 2) = n + 1 := by ring
  have hhalf : ((n : ℝ) + 1) / 2 + 1 / 2 = n / 2 + 1 := by ring
  have hexp : 1 - ((n : ℝ) + 1) = -(n : ℝ) := by ring
  have hdup := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + 1) / 2)
  -- Normalize the two Gamma arguments and the exponent in the duplication formula.
  rw [hdouble, hhalf, hexp] at hdup
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_neg (by norm_num), Real.rpow_natCast] at hdup
  have htwo : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hgamma : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [mul_right_comm (n.factorial : ℝ), ← div_eq_mul_inv] at hdup
  have hscaled :
      Real.Gamma ((n + 1) / 2) * Real.Gamma (n / 2 + 1) * (2 : ℝ) ^ n =
        n.factorial * Real.sqrt Real.pi := (eq_div_iff htwo).mp hdup
  rw [unitBallVolume_toReal_eq, mul_pow, ← mul_div_assoc, div_eq_div_iff hgamma hsqrt]
  linear_combination -(Real.sqrt Real.pi) ^ n * hscaled

end TauCeti

/-- A disc of radius `r ≥ 0` in the Euclidean plane has area `r ^ 2 π`. -/
theorem EuclideanSpace.volume_ball_fin_two_eq_ofReal (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) : volume (ball x r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hr]
