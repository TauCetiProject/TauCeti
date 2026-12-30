/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Size
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# The logarithmic jet coefficient on admissible data

The two auxiliary prime windows bound their product. The host scale estimate then gives
bounds on the coefficient `log(M/Ω)` of the derivative order in the jet size. For admissible data,
`AdmissibleData.rootDiscr_hostField_le_b` bounds the host root discriminant by the large cutoff.
`AdmissibleData.abs_log_auxiliaryLevel_mul_rootDiscr_div_le` bounds the absolute value of
`log(M * rd_E / (2 * π))` by `23 * log b`, with `rd_E` the host root discriminant.

## References

* The absolute bound corresponds to `New.Data.abs_log_M_mul_rootDisc_le` in
  `New/Reduction/Data/Sizes.lean` of grh-lean (https://github.com/lsernau/grh-lean,
  commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open NumberField Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- Multiplying the two auxiliary prime windows gives the window for their product. -/
theorem auxiliaryLevel_mem_Icc :
    (D.p₀ : ℝ) * D.p₁ ∈ Set.Icc ((D.b : ℝ) ^ 20) ((D.b : ℝ) ^ 22) := by
  constructor
  · rw [show (20 : ℕ) = 10 + 10 by decide, pow_add]
    exact_mod_cast Nat.mul_le_mul D.p₀_mem.1 D.p₁_mem.1
  · rw [show (22 : ℕ) = 11 + 11 by decide, pow_add]
    exact_mod_cast Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2

/-- On admissible data the logarithmic jet coefficient `log(M/Ω)` lies between `20 log b` and
`23 log b`, where `M` is the product of the two auxiliary primes. -/
theorem log_auxiliaryLevel_div_jetScale_mem_Icc :
    log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e))) ∈
      Set.Icc (20 * log (D.b : ℝ)) (23 * log (D.b : ℝ)) := by
  have hdyadic := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ D.e) D.length_mem.2 22
  have hsqrt : √(x : ℝ) ^ 22 = (x : ℝ) ^ 11 := by
    rw [show 22 = 2 * 11 by decide, pow_mul, sq_sqrt (Nat.cast_nonneg x)]
  rw [mul_pow, ← pow_mul', hsqrt] at hdyadic
  exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le
    D.chainLength_sq_mem.1 (by rw [← pow_mul']) hdyadic (D.pow_x_le_b (by decide))
    D.auxiliaryLevel_mem_Icc

/-- On admissible data the host root discriminant is at most the large cutoff `b`. -/
theorem rootDiscr_hostField_le_b :
    rootDiscr (P.hostField (22 * D.e)) ≤ (D.b : ℝ) :=
  D.rootDiscr_hostField_mem_Icc.2.trans (by exact_mod_cast D.pow_x_le_b (n := 12) (by decide))

/-- For admissible data, the absolute value of `log(M * rd_E / (2 * π))` is at most
`23 * log b`, with `M` the product of the auxiliary primes and `rd_E` the host root discriminant. -/
theorem abs_log_auxiliaryLevel_mul_rootDiscr_div_le :
    |log ((D.p₀ : ℝ) * D.p₁ * rootDiscr (P.hostField (22 * D.e)) / (2 * π))| ≤
      23 * log (D.b : ℝ) := by
  have hrd := TauCeti.NumberField.one_le_rootDiscr (P.hostField (22 * D.e))
  obtain ⟨hxx₁, hx₁b⟩ := D.x_le_x₁_and_x₁_le_b
  have hb : (8 : ℝ) ≤ D.b := by
    exact_mod_cast (by decide : 8 ≤ 3 ^ 8).trans
      (D.three_pow_eight_le_cutoff.trans (hxx₁.trans hx₁b))
  have hM : 2 * π ≤ (D.p₀ : ℝ) * D.p₁ := calc
    _ ≤ (8 : ℝ) := by linarith [Real.pi_lt_four]
    _ ≤ (D.b : ℝ) := hb
    _ ≤ (D.b : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by decide)
    _ ≤ _ := D.auxiliaryLevel_mem_Icc.1
  have hM₀ : 0 ≤ (D.p₀ : ℝ) * D.p₁ := by positivity
  have hrd₀ := zero_le_one.trans hrd
  have hquot : 1 ≤ (D.p₀ : ℝ) * D.p₁ * rootDiscr (P.hostField (22 * D.e)) / (2 * π) :=
    (one_le_div₀ (by positivity : 0 < 2 * π)).2 (hM.trans (le_mul_of_one_le_right hM₀ hrd))
  rw [abs_of_nonneg (log_nonneg hquot)]
  calc
    _ ≤ log ((D.b : ℝ) ^ 22 * D.b) := by
      apply log_le_log (zero_lt_one.trans_le hquot)
      exact (div_le_self (mul_nonneg hM₀ hrd₀) (by linarith [pi_gt_three])).trans
        (mul_le_mul D.auxiliaryLevel_mem_Icc.2 D.rootDiscr_hostField_le_b hrd₀ (by positivity))
    _ = _ := by rw [← pow_succ, log_pow]; norm_num

end TauCeti.OneSidedBound.AdmissibleData
