/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences

/-!
# The generalized exponential integral

We define `Complex.expIntegralE` using the principal complex power and
`Complex.upperIncompleteGamma` (DLMF 8.19.1). The values at orders zero, one,
and two follow from the shape-one value and the upper incomplete Gamma recurrence.
-/

public section

namespace Complex

/-- The generalized exponential integral `E_p(z) = z^(p - 1) Γ(1 - p, z)` (DLMF 8.19.1). -/
noncomputable def expIntegralE (p z : ℂ) : ℂ :=
  z ^ (p - 1) * upperIncompleteGamma (1 - p) z

/-- The definition of the generalized exponential integral at arbitrary order. -/
theorem expIntegralE_def (p z : ℂ) :
    expIntegralE p z = z ^ (p - 1) * upperIncompleteGamma (1 - p) z := by
  rw [expIntegralE]

/-- At order zero, `E_0(z) = exp (-z) / z`. -/
@[simp]
theorem expIntegralE_zero (z : ℂ) : expIntegralE 0 z = exp (-z) / z := by
  rw [expIntegralE_def]
  simp only [zero_sub, cpow_neg_one, sub_zero, upperIncompleteGamma_one_left, div_eq_mul_inv]
  exact mul_comm _ _

/-- At order one, `E_1(z) = Γ(0, z)`. -/
@[simp]
theorem expIntegralE_one (z : ℂ) : expIntegralE 1 z = upperIncompleteGamma 0 z := by
  rw [expIntegralE_def, sub_self, cpow_zero, one_mul]

/-- For `z` in the slit plane, `E_2(z) = exp (-z) - z * E_1(z)` (DLMF 8.19.12). -/
theorem expIntegralE_two {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE 2 z = exp (-z) - z * expIntegralE 1 z := by
  have hrec : upperIncompleteGamma 0 z =
      -upperIncompleteGamma (-1) z + z⁻¹ * exp (-z) := by
    simpa only [neg_add_cancel, neg_one_mul, cpow_neg_one] using
      upperIncompleteGamma_add_one hz (-1)
  have hp : (2 - 1 : ℂ) = 1 := by norm_num
  have hq : (1 - 2 : ℂ) = -1 := by norm_num
  have hinv : z * (z⁻¹ * exp (-z)) = exp (-z) := by
    rw [← mul_assoc, mul_inv_cancel₀ (slitPlane_ne_zero hz), one_mul]
  rw [expIntegralE_one, expIntegralE_def, hp, hq, cpow_one]
  apply eq_sub_of_add_eq
  rw [hrec, mul_add, mul_neg, hinv, add_neg_cancel_left]

end Complex
