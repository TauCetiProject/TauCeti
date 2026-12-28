/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Integral
import TauCeti.Analysis.Polynomial.Exp.Integral

/-!
# Padé approximants of `e^{-x}` on the half-line

Let `p = padeNum m n` and `q = padeDen m n` be the numerator and the denominator of the `[m/n]`
Padé approximant of `eᶻ`. On the negative real axis `z = -x`, `x ≥ 0`, the denominator is real and
positive, so `p(-x) / q(-x)` approximates `e^{-x}` on the half-line `[0, ∞)` without poles.

For the `[m/3m]` approximants the error is at most `3^{-3m}` uniformly on `[0, ∞)`: by Perron's
integrals, `(4m)! q(-x) = ∫₀^∞ (t(t + x)³)ᵐ e⁻ᵗ dt`, and the error times `(4m)! q(-x)` is, up to
sign, `∫₀^x (t³(x - t))ᵐ e⁻ᵗ dt`; the identity
`t(x + t)³ = 27 t³ (x - t) + t(x + 7t)(x - 2t)²` compares the two integrands on `[0, x]`.

## Main results

* `TauCeti.norm_exp_neg_sub_pade_le`: for `x ≥ 0` the `[m/3m]` approximant has a positive
  denominator at `-x` and `‖e^{-x} - p(-x) / q(-x)‖ ≤ (1 / 3) ^ (3m)`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, (5.19), p. 143, proof p. 144.
-/

public section

open Set
open scoped Nat ComplexOrder

namespace TauCeti

/-- The `[m/3m]` Padé approximant `p / q` of the exponential approximates `e^{-x}` on `[0, ∞)`
with error at most `3^{-3m}`: for `x ≥ 0` the denominator `q(-x)` is real and positive, in the
order `ComplexOrder`, and `‖e^{-x} - p(-x) / q(-x)‖ ≤ (1 / 3) ^ (3m)`. -/
theorem norm_exp_neg_sub_pade_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeDen m (3 * m)).eval (-(x : ℂ)) ∧
      ‖(Real.exp (-x) : ℂ) -
          (padeNum m (3 * m)).eval (-(x : ℂ)) / (padeDen m (3 * m)).eval (-(x : ℂ))‖ ≤
        (1 / 3 : ℝ) ^ (3 * m) := by
  have hq := eval_neg_ofReal_padeDen_pos m (3 * m) hx
  refine ⟨hq, ?_⟩
  have hD : 0 < ∫ t in Ioi (0 : ℝ), (t + x) ^ (3 * m) * t ^ m * Real.exp (-t) := by
    have h := mul_pos (by positivity : (0 : ℂ) < ((m + 3 * m)! : ℂ)) hq
    rwa [factorial_mul_eval_neg_ofReal_padeDen_eq_integral, Complex.zero_lt_real] at h
  have hbound := three_pow_mul_integral_pow_mul_one_sub_pow_mul_exp_le_integral_Ioi m hx
  rw [norm_exp_neg_sub_pade_eq m (3 * m) hq.ne', abs_of_nonneg hx, abs_of_pos hD]
  rw [one_div_pow, div_le_div_iff₀ hD (by positivity), one_mul]
  simpa only [mul_comm] using hbound

end TauCeti
