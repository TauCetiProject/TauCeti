/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of factorial-normalized monomials

`TauCeti.intervalIntegral.integral_pow_div_factorial` integrates `t^j / j!` from zero to
any real endpoint, and `TauCeti.intervalIntegral.mul_integral_comp_mul_pow_div_factorial` gives
its linearly scaled form `c * ∫ t in 0..z, (c * t)^j / j! = (c * z)^(j + 1) / (j + 1)!`.
They give the kernel for repeated integration one order higher.

## References

* G. Strang and E. Herman, *Calculus Volume 1*, OpenStax, §5.4, power rule for integrals.
  Here the monomial is scaled by the reciprocal of its degree factorial.
-/

public section

namespace TauCeti.intervalIntegral

/-- The factorial-normalized monomial `t^j / j!` integrates from `0` to `z` to
`z^(j + 1) / (j + 1)!`. -/
theorem integral_pow_div_factorial (j : ℕ) (z : ℝ) :
    (∫ t in (0 : ℝ)..z, t ^ j / (j.factorial : ℝ)) = z ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  rw [_root_.intervalIntegral.integral_div, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, div_div, mul_comm ((j : ℝ) + 1)]

/-- Scaling the variable by `c` in `integral_pow_div_factorial`:
`c * ∫ t in 0..z, (c * t) ^ j / j! = (c * z) ^ (j + 1) / (j + 1)!`. -/
theorem mul_integral_comp_mul_pow_div_factorial (c : ℝ) (j : ℕ) (z : ℝ) :
    c * ∫ t in (0 : ℝ)..z, (c * t) ^ j / (j.factorial : ℝ) =
      (c * z) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  have h := _root_.intervalIntegral.smul_integral_comp_mul_left
    (f := fun x : ℝ => x ^ j / (j.factorial : ℝ)) (a := 0) (b := z) c
  rw [smul_eq_mul, mul_zero, integral_pow_div_factorial] at h
  exact h

end TauCeti.intervalIntegral
