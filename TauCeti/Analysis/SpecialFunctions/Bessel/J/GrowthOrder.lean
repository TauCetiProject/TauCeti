/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Normalized
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.GrowthOrder

/-!
# Growth of the normalized Bessel function

The order bound follows by composing the regularized `₀F₁` with a quadratic polynomial.
-/

public section

open TauCeti

namespace Complex

/-- The normalized Bessel function `𝔧_ν` has order at most one, for every complex `ν`. -/
theorem orderLE_besselJNormalized (ν : ℂ) : OrderLE (besselJNormalized ν) 1 := by
  have h := (((orderLE_regularizedHGFun_zero_singleton (ν + 1)).comp_mul_add (-4⁻¹) 0).comp_pow
    2).const_mul (Gamma (ν + 1))
  convert h using 1
  · funext z
    rw [besselJNormalized_def]
    ring_nf
  · norm_num

end Complex
