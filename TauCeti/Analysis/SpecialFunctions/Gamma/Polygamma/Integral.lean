/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma

import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues
import TauCeti.MeasureTheory.Integral.Exp.Decay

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
  Physics*, Wiley, 1996, (3.12), p. 55.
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
  -- `1 / (1 - e^{-t})` differs from `1 / t` by at most `1`
  refine Integrable.mono' ((integrableOn_pow_mul_exp_neg_mul_Ioi (n - 1) hz).add
    (integrableOn_pow_mul_exp_neg_mul_Ioi n hz))
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hk : |1 / (1 - Real.exp (-t))| ≤ 1 / t + 1 := by
    have h := abs_one_div_sub_one_div_one_sub_exp_neg_le t
    rw [abs_sub_comm] at h
    linarith [abs_sub_abs_le_abs_sub (1 / (1 - Real.exp (-t))) (1 / t),
      abs_of_pos (one_div_pos.2 ht)]
  have hnorm : ‖(1 - exp (-t : ℂ))⁻¹‖ = |1 / (1 - Real.exp (-t))| := by
    rw [one_div, ← Real.norm_eq_abs, ← norm_real]
    push_cast
    rfl
  have hpow : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hn]
  calc ‖(t : ℂ) ^ n * (exp (-(z * t)) / (1 - exp (-t)))‖
      = t ^ n * Real.exp (-(z.re * t)) * |1 / (1 - Real.exp (-t))| := by
        rw [div_eq_mul_inv, norm_mul, norm_mul, hnorm, norm_pow, norm_real,
          Real.norm_of_nonneg ht.le, norm_exp]
        simp [mul_assoc]
    _ ≤ t ^ n * Real.exp (-(z.re * t)) * (1 / t + 1) := by gcongr
    _ = t ^ (n - 1) * Real.exp (-(z.re * t)) + t ^ n * Real.exp (-(z.re * t)) := by
        rw [hpow]
        field_simp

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
