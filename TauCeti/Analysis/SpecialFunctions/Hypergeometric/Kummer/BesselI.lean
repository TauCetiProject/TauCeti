/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SecondTransformation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Kummer's second transformation and the modified Bessel function of the first kind

The regularized form of DLMF 13.6.9 holds at every complex order, including the poles of
`Γ(ν + ½)`. The proof is adapted from B. Braams, `lean-DLMF`, `DLMF/Confluent/RelationsBessel.lean`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open scoped Real

namespace Complex

/-- Kummer's second transformation in terms of `I_ν` (DLMF 13.6.9), with principal powers
and the regularized hypergeometric function. -/
theorem cpow_mul_exp_neg_mul_regularizedHGFun_eq_besselI (ν z : ℂ) :
    (2 * z) ^ ν * (cexp (-z) * regularizedHGFun {ν + 1 / 2} {2 * ν + 1} (2 * z)) =
      √π * besselI ν z * (Gamma (ν + 1 / 2))⁻¹ := by
  have h := ofReal_mul_cpow_mul_ofReal_cpow_neg_two_mul z ν (zero_lt_two (α := ℝ))
  rw [ofReal_ofNat] at h
  rw [show 2 * ν + 1 = 2 * (ν + 1 / 2) by ring, exp_neg_mul_kummer_two_mul_eq_div_Gamma,
    show 1 - 2 * (ν + 1 / 2) = -(2 * ν) by ring, show ν + 1 / 2 + 1 / 2 = ν + 1 by ring,
    show z ^ 2 / 4 = (z / 2) ^ 2 by ring, besselI_def, ← h]
  ring

end Complex
