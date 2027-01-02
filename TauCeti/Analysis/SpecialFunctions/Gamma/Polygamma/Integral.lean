/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues
import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Continuation

/-!
# The Laplace representation of the polygamma functions

For `n ≥ 1` and `Re z > 0` the polygamma function `ψ⁽ⁿ⁾ = Complex.polygamma n` is a Laplace
transform,

`ψ⁽ⁿ⁾(z) = (-1)ⁿ⁺¹ ∫₀^∞ tⁿ e^{-zt} / (1 - e^{-t}) dt`,

and the integral converges absolutely. It is the Gamma integral of the Hurwitz series
`ψ⁽ⁿ⁾(z) = (-1)ⁿ⁺¹ n! ζ_H(n + 1, z)` (`Complex.polygamma_eq_complexHurwitzSeries`,
`TauCeti.complexHurwitzSeries_eq_integral`).

## Main results

* `Complex.integrableOn_pow_mul_exp_neg_mul_div_one_sub_exp_neg`: absolute convergence.
* `Complex.polygamma_eq_integral`: the Laplace representation.

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (3.12), p. 55, gives the Laplace representation of `ψ`.
  Differentiating it `n` times gives the formula here.
-/

public section

open MeasureTheory Set TauCeti
open scoped Nat

namespace Complex

/-- For `n ≥ 1` and `Re z > 0` the integrand `tⁿ e^{-zt} / (1 - e^{-t})` of the Laplace
representation of `ψ⁽ⁿ⁾` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_mul_div_one_sub_exp_neg {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * (exp (-(z * t)) / (1 - exp (-t)))) (Ioi 0) := by
  simpa only [add_sub_cancel_right, cpow_natCast] using
    integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg (s := n + 1) (by simp; omega) hz

/-- **Laplace representation of the polygamma functions**: for `n ≥ 1` and `Re z > 0`,
`ψ⁽ⁿ⁾(z) = (-1)ⁿ⁺¹ ∫₀^∞ tⁿ e^{-zt} / (1 - e^{-t}) dt`. -/
theorem polygamma_eq_integral {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.re) :
    polygamma n z = (-1) ^ (n + 1) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * (exp (-(z * t)) / (1 - exp (-t))) := by
  rw [polygamma_eq_complexHurwitzSeries hn (ne_neg_natCast_of_re_pos hz),
    complexHurwitzSeries_eq_integral (by simp; omega) hz, Gamma_nat_eq_factorial,
    mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  simp only [add_sub_cancel_right, cpow_natCast]

end Complex
