/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import TauCeti.Analysis.Complex.IntegerCompl

/-!
# Kummer's second transformation for Tricomi's function

Kummer's second transformation relates `Complex.kummerULog a b w` to
`Complex.kummerULog (a - b + 1) (2 - b) w` by the factor `exp ((1 - b) * w)`.
It holds for all parameters on the logarithmic plane, and supplies the polynomial cases
with `a - b + 1` a nonpositive integer. The identity follows from the symmetry of the
bracket off the integers and continuity in `b`. On the principal branch it reads
`U(a, b, z) = z^{1 - b} U(a - b + 1, 2 - b, z)` for every `z ≠ 0`
(`Complex.kummerU_eq_cpow_mul_kummerU`). Combined with `U(0, b, z) = 1` it gives the elementary
case `U(a, a + 1, z) = z^{-a}` (DLMF 13.6.4, `Complex.kummerULog_add_one`,
`Complex.kummerU_add_one`).

## References

* NIST Digital Library of Mathematical Functions, 13.2.40, <https://dlmf.nist.gov/13.2.E40>,
  and 13.6.4, <https://dlmf.nist.gov/13.6.E4>.
-/

public section

noncomputable section

open scoped Real

namespace Complex

/-- **Kummer's second transformation** (DLMF 13.2.40) on the logarithmic plane:
`U(a, b, e^w) = e^{(1 - b) w} U(a - b + 1, 2 - b, e^w)` for all complex `a`, `b` and `w`. -/
theorem kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub (a b w : ℂ) :
    kummerULog a b w = exp ((1 - b) * w) * kummerULog (a - b + 1) (2 - b) w := by
  have hU : Continuous fun c => kummerULog a c w := by fun_prop
  have hV : Continuous fun c => exp ((1 - c) * w) * kummerULog (a - c + 1) (2 - c) w := by
    fun_prop
  -- both sides are continuous in `b`, and they agree on the dense set of noninteger `b`
  refine congrFun (hU.ext_on dense_integerComplement hV ?_) b
  intro c hc
  beta_reduce
  have hc' : ∀ k : ℤ, c ≠ k := fun k hk => mem_integerComplement_iff.mp hc ⟨k, hk.symm⟩
  have hc₂ : ∀ k : ℤ, 2 - c ≠ k := fun k hk => hc' (2 - k) (by
    push_cast
    linear_combination -hk)
  -- off the integers, this is the symmetry of the bracket
  have hs : sin (π * (2 - c)) = -sin (π * c) := by
    -- write the argument as `2π - πc`, the form of `sin_two_pi_sub`
    rw [show π * (2 - c) = 2 * π - π * c by ring, sin_two_pi_sub]
  have he : exp ((1 - c) * w) * exp ((c - 1) * w) = 1 := by
    -- the exponents add up to `0`
    rw [← exp_add, show (1 - c) * w + (c - 1) * w = 0 by ring, exp_zero]
  rw [kummerULog_eq_div_sin _ hc', kummerULog_eq_div_sin _ hc₂,
    kummerUBracket_sub_add_one_two_sub, hs, div_neg]
  linear_combination (-(π / sin (π * c) * kummerUBracket a c w)) * he

/-- **Kummer's second transformation** (DLMF 13.2.40) on the principal branch:
`U(a, b, z) = z^{1 - b} U(a - b + 1, 2 - b, z)` for all complex `a`, `b` and every `z ≠ 0`. -/
theorem kummerU_eq_cpow_mul_kummerU (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerU a b z = z ^ (1 - b) * kummerU (a - b + 1) (2 - b) z := by
  rw [kummerU_def, kummerU_def, kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub,
    cpow_def_of_ne_zero hz, mul_comm (log z)]

/-- The elementary case `U(a, a + 1, exp w) = exp (-a w)` on the logarithmic plane, at every
parameter (DLMF 13.6.4). -/
@[simp]
theorem kummerULog_add_one (a w : ℂ) : kummerULog a (a + 1) w = exp (-(a * w)) := by
  rw [kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub, show a - (a + 1) + 1 = 0 by ring,
    kummerULog_zero_left, mul_one]
  congr 1
  ring

/-- **DLMF 13.6.4**: `U(a, a + 1, z) = z ^ (-a)` on the principal branch, for `z ≠ 0` and every
`a`. -/
@[simp]
theorem kummerU_add_one (a : ℂ) {z : ℂ} (hz : z ≠ 0) : kummerU a (a + 1) z = z ^ (-a) := by
  rw [kummerU_def, kummerULog_add_one, cpow_def_of_ne_zero hz, mul_neg, mul_comm]

end Complex
