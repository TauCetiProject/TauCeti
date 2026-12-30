/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.UnitBall.Basic

/-!
# Kinematic constants

We define the Crofton constants `TauCeti.kinematicConst` using Euclidean unit ball volumes.
The duplication formula for `Real.Gamma` gives the closed form `TauCeti.kinematicConst_eq`.
-/

public section

noncomputable section

namespace TauCeti

/-- The Crofton constant `c^r_s = r! ω_r / (s! ω_s)`, with `ω_n` the real value of
`TauCeti.unitBallVolume n`. See Schneider–Weil, p. 172. -/
def kinematicConst (r s : ℕ) : ℝ :=
  (r.factorial * (unitBallVolume r).toReal) / (s.factorial * (unitBallVolume s).toReal)

/-- The defining quotient of factorial-weighted Euclidean unit ball volumes for `c^r_s`. -/
theorem kinematicConst_def (r s : ℕ) :
    kinematicConst r s =
      (r.factorial * (unitBallVolume r).toReal) / (s.factorial * (unitBallVolume s).toReal) :=
  (rfl)

/-- The Crofton constant `c^r_s` is positive for all natural indices. -/
theorem kinematicConst_pos (r s : ℕ) : 0 < kinematicConst r s := by
  rw [kinematicConst_def]
  exact div_pos (factorial_mul_unitBallVolume_toReal_pos r)
    (factorial_mul_unitBallVolume_toReal_pos s)

/-- The Crofton constant `c^r_s` is nonzero for all natural indices. -/
theorem kinematicConst_ne_zero (r s : ℕ) : kinematicConst r s ≠ 0 :=
  (kinematicConst_pos r s).ne'

/-- The Crofton constant with equal indices is one. -/
@[simp]
theorem kinematicConst_self (r : ℕ) : kinematicConst r r = 1 := by
  rw [kinematicConst_def, div_self (factorial_mul_unitBallVolume_toReal_pos r).ne']

/-- Crofton constants with a shared middle index satisfy `c^r_s * c^s_t = c^r_t`. -/
theorem kinematicConst_mul_kinematicConst (r s t : ℕ) :
    kinematicConst r s * kinematicConst s t = kinematicConst r t := by
  simp only [kinematicConst_def]
  exact div_mul_div_cancel₀ (factorial_mul_unitBallVolume_toReal_pos s).ne'

/-- The Gamma-function evaluation of `c^r_s`, valid for all natural indices with the
integer exponent `r - s`. -/
theorem kinematicConst_eq (r s : ℕ) :
    kinematicConst r s = (2 * Real.sqrt Real.pi) ^ ((r : ℤ) - s) *
      Real.Gamma ((r + 1) / 2) / Real.Gamma ((s + 1) / 2) := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  have hbase : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  have hgamma : Real.Gamma ((s + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp only [kinematicConst_def, factorial_mul_unitBallVolume_toReal_eq,
    zpow_sub₀ hbase, zpow_natCast]
  field_simp

end TauCeti
