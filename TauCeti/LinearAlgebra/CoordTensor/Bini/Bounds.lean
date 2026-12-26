/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Bini
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# The numerical exponent bound of Bini, Capovani, Lotti and Romani

The degree-one approximation with ten terms for multiplying a `2 × 2` matrix by a `2 × 3`
matrix gives `ω ≤ 3 log₁₂ 10`. The strict numerical bound `3 log₁₂ 10 < 2.78` therefore
gives `ω < 2.78` over every commutative ring, including the trivial ring.

## Main results

* `TauCeti.CoordTensor.matMulExponent_lt_139_div_50`: the matrix multiplication exponent
  is less than `2.78`.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), Corollary 6.7, p. 28.
-/

public section

namespace TauCeti.CoordTensor

/-- **Bini, Capovani, Lotti and Romani.** Over every commutative ring, the matrix
multiplication exponent is strictly less than `2.78`. -/
theorem matMulExponent_lt_139_div_50 (F : Type*) [CommRing F] :
    matMulExponent F < 139 / 50 := by
  simpa only [show (2.78 : ℝ) = 139 / 50 by norm_num] using
    (matMulExponent_le_three_mul_logb_twelve_ten F).trans_lt three_mul_logb_twelve_ten_lt

end TauCeti.CoordTensor
