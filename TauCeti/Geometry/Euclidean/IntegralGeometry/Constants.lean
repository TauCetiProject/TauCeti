/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.UnitBall

/-!
# Kinematic constants

We define the Crofton constants `TauCeti.kinematicConst` using Euclidean unit ball volumes.
The duplication formula for `Real.Gamma` gives the closed form `TauCeti.kinematicConst_eq`.
-/

public section

noncomputable section

namespace TauCeti

/-- The Crofton constant `c^r_s = r! κ_r / (s! κ_s)`, with `κ_n` the real volume of the
`n`-dimensional Euclidean unit ball. See Schneider–Weil, p. 172. -/
def kinematicConst (r s : ℕ) : ℝ :=
  (r.factorial * (unitBallVolume r).toReal) / (s.factorial * (unitBallVolume s).toReal)

/-- The defining quotient of factorial-weighted Euclidean unit ball volumes for `c^r_s`. -/
@[simp]
theorem kinematicConst_apply (r s : ℕ) :
    kinematicConst r s =
      (r.factorial * (unitBallVolume r).toReal) / (s.factorial * (unitBallVolume s).toReal) :=
  (rfl)

/-- The Gamma-function evaluation of `c^r_s`, valid for all natural indices with the
integer exponent `r - s`. -/
theorem kinematicConst_eq (r s : ℕ) :
    kinematicConst r s = (2 * Real.sqrt Real.pi) ^ ((r : ℤ) - s) *
      Real.Gamma ((r + 1) / 2) / Real.Gamma ((s + 1) / 2) := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  have hbase : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  simp only [kinematicConst_apply, factorial_mul_unitBallVolume_toReal_eq]
  rw [div_div_div_cancel_right₀ hsqrt]
  rw [zpow_sub₀ hbase, zpow_natCast, zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end TauCeti
