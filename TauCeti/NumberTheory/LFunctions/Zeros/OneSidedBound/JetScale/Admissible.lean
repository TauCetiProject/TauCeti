/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks

/-!
# The logarithmic jet coefficient on admissible data

The two auxiliary prime windows bound their product. The host scale estimate then gives
bounds on the coefficient `log(M/Ω)` of the derivative order in the jet size.
-/

public section

open Real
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

end TauCeti.OneSidedBound.AdmissibleData
