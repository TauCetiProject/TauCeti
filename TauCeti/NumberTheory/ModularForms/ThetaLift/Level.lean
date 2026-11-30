/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The logarithmic window for the level of a theta-lift chain

The level prime is chosen in a short logarithmic interval. Its lower endpoint depends on the
length of the chain, the mean of the log weights, the auxiliary level and the root discriminant.
The bound `logLevelMin_mem_Icc` controls that endpoint in terms of the chain length and scale.

The endpoint follows `New.Parameters.logLevelMin` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open Real Set

namespace TauCeti.ThetaLift

/-- The lower endpoint of the window for the logarithm of the level prime. Here `m` is the length
of the chain, `meanLogWeight` is the mean of the logarithmic weights, `M` is the auxiliary level,
`D` is the root discriminant and `L` is the logarithm of the scale. -/
def logLevelMin (m : ℕ) (meanLogWeight M D L : ℝ) : ℝ :=
  m * meanLogWeight + ((m : ℝ) - 1) * log (M * D / (2 * π)) - (15 / 2) * L

/-- Expand the lower endpoint for the logarithm of the level prime in terms of the chain
length `m`, mean log weight, auxiliary level `M`, root discriminant `D`, and log scale `L`. -/
@[simp]
theorem logLevelMin_def (m : ℕ) (meanLogWeight M D L : ℝ) :
    logLevelMin m meanLogWeight M D L =
      m * meanLogWeight + ((m : ℝ) - 1) * log (M * D / (2 * π)) - (15 / 2) * L := by
  rw [logLevelMin]

/-- The lower endpoint is between `m * L` and `24 * m * L` when `2 ≤ m`, `log (2 * π) ≤ L`,
the mean log weight is in `[0,L]`, the auxiliary level is in `[exp(20L),exp(22L)]` and the
root discriminant is in `[1,exp L]`. -/
theorem logLevelMin_mem_Icc {m : ℕ} {w M D L : ℝ} (hm : 2 ≤ m) (hL : log (2 * π) ≤ L)
    (hw : w ∈ Icc 0 L) (hM : M ∈ Icc (exp (20 * L)) (exp (22 * L)))
    (hD : D ∈ Icc 1 (exp L)) : logLevelMin m w M D L ∈ Icc (m * L) (24 * m * L) := by
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hMpos := (exp_pos _).trans_le hM.1
  have hDpos : 0 < D := zero_lt_one.trans_le hD.1
  have hπ : 0 < log (2 * π) := log_pos (by linarith [pi_gt_three])
  have hMlo : 20 * L ≤ log M := (le_log_iff_exp_le hMpos).2 hM.1
  have hMhi : log M ≤ 22 * L := (log_le_iff_le_exp hMpos).2 hM.2
  have hDlo : 0 ≤ log D := log_nonneg hD.1
  have hDhi : log D ≤ L := (log_le_iff_le_exp hDpos).2 hD.2
  have hlog : log (M * D / (2 * π)) = log M + log D - log (2 * π) := by
    rw [log_div (mul_ne_zero hMpos.ne' hDpos.ne') (by positivity),
      log_mul hMpos.ne' hDpos.ne']
  have hlo : 19 * L ≤ log (M * D / (2 * π)) := by linarith
  have hhi : log (M * D / (2 * π)) ≤ 23 * L := by linarith
  have hm₀ : 0 ≤ (m : ℝ) - 1 := by linarith
  rw [logLevelMin_def, mem_Icc]
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg m) hw.1,
      mul_le_mul_of_nonneg_left hlo hm₀,
      mul_nonneg (sub_nonneg.mpr hm') (hπ.le.trans hL)]
  · nlinarith [mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left hhi hm₀]

end TauCeti.ThetaLift
