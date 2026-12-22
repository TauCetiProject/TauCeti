/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The residues of `cot (π z)`

At every integer `n` the function `z ↦ cot (π z) = cos (π z) / sin (π z)` has a simple pole: the
sine has a simple zero there, with derivative `π (−1)ⁿ` (`Complex.deriv_sin_pi_mul_intCast`), and
the cosine is `(−1)ⁿ`. By the residue formula at a simple zero of the denominator
(`TauCeti.Contour.residue_div_of_zero_deriv_ne_zero`), the residue is `(−1)ⁿ / (π (−1)ⁿ) = 1 / π`.

## Main results

* `TauCeti.Contour.residue_cot_pi_mul_intCast`: the residue of `z ↦ cot (π z)` at an integer is
  `1 / π`.
-/

public section

open scoped Real

namespace TauCeti.Contour

/-- **The residue of `cot (π z)` at an integer** `n` is `1 / π`: the sine has a simple zero at `n`,
with derivative `π (−1)ⁿ`, and the cosine there is `(−1)ⁿ`. -/
theorem residue_cot_pi_mul_intCast (n : ℤ) :
    residue (fun z : ℂ ↦ Complex.cot (π * z)) n = 1 / π := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hn : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
  simp_rw [Complex.cot_eq_cos_div_sin]
  rw [residue_div_of_zero_deriv_ne_zero (by fun_prop) (by fun_prop)
      (by rw [mul_comm]; exact Complex.sin_int_mul_pi n)
      (by rw [Complex.deriv_sin_pi_mul_intCast]; exact mul_ne_zero hπ hn),
    Complex.deriv_sin_pi_mul_intCast, mul_comm (π : ℂ) n, Complex.cos_int_mul_pi]
  field_simp

end TauCeti.Contour
