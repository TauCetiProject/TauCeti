/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Laplace

/-!
# The lower incomplete Gamma function as an integral of a Bessel function

For `Re a > 0` and every complex `z`,
`γ(a, z) = z^{a/2} ∫₀^∞ e^{−t} t^{a/2−1} J_a(2√(zt)) dt` (DLMF 8.6.2). This is the Laplace transform
that adds the upper parameter `a` to `₀F₁(; a + 1; ·)`, which gives Kummer's function
`₁F₁(a; a + 1; ·)`.

## Main results

* `Complex.integrableOn_exp_neg_mul_cpow_mul_besselJ`: the integral converges absolutely.
* `Complex.lowerIncompleteGamma_eq_cpow_mul_integral_besselJ`: DLMF 8.6.2.

## References

* NIST *Digital Library of Mathematical Functions*, 8.6.2, <https://dlmf.nist.gov/8.6.E2>.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-- For `t > 0` the integrand of DLMF 8.6.2 is `z^{a/2}` times the Laplace integrand
`e^{−t} t^{a−1} 𝐅(; a + 1; −z t)`. -/
private theorem exp_neg_mul_cpow_mul_besselJ (a z : ℂ) {t : ℝ} (ht : 0 < t) :
    cexp (-t) * (t : ℂ) ^ (a / 2 - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ)) =
      z ^ (a / 2) *
        ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * regularizedHGFun 0 {a + 1} (-z * t)) := by
  have hpow : (t : ℂ) ^ (a - 1) = (t : ℂ) ^ (a / 2 - 1) * (t : ℂ) ^ (a / 2) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
    ring_nf
  have hsplit : (z * t) ^ (a / 2) = z ^ (a / 2) * (t : ℂ) ^ (a / 2) := by
    rw [mul_comm, ofReal_mul_cpow ht.le, mul_comm]
  rw [besselJ_two_mul_cpow_one_div_two, hsplit, hpow, neg_mul]
  push_cast
  ring

/-- **Convergence of DLMF 8.6.2**: for `Re a > 0` and every `z`, the integrand
`e^{−t} t^{a/2−1} J_a(2√(zt))` is absolutely integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_cpow_mul_besselJ {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    IntegrableOn (fun t : ℝ =>
      cexp (-t) * (t : ℂ) ^ (a / 2 - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ))) (Ioi 0) :=
  by
  -- the Laplace transform with rate `w = 1`
  have h := TauCeti.integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi (a := 0)
    (b := {a + 1}) (w := 1) (z := -z) (by simp) ha (by simp) (by simp)
  refine IntegrableOn.congr_fun (h.const_mul (z ^ (a / 2))) (fun t ht => ?_) measurableSet_Ioi
  rw [exp_neg_mul_cpow_mul_besselJ a z ht, one_mul, ofReal_exp, ofReal_neg, mul_comm (cexp _)]

/-- **DLMF 8.6.2**: for `Re a > 0` and every `z`,
`γ(a, z) = z^{a/2} ∫₀^∞ e^{−t} t^{a/2−1} J_a(2√(zt)) dt`, with the principal square root and
principal powers. The integral converges by
`Complex.integrableOn_exp_neg_mul_cpow_mul_besselJ`. -/
theorem lowerIncompleteGamma_eq_cpow_mul_integral_besselJ {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    lowerIncompleteGamma a z =
      z ^ (a / 2) * ∫ t in Ioi (0 : ℝ),
        cexp (-t) * (t : ℂ) ^ (a / 2 - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have hz : z ^ a = z ^ (a / 2) * z ^ (a / 2) := by
    rw [← sq, ← cpow_mul_ofNat, div_mul_cancel₀ _ two_ne_zero]
  have hL := regularizedHGFun_cons_eq_laplace (a₀ := a) (a := 0) (b := {a + 1}) (z := -z)
    (by simp) ha (by simp)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => exp_neg_mul_cpow_mul_besselJ a z ht,
    integral_const_mul, lowerIncompleteGamma_def, regularizedGamma_def,
    tricomiIncompleteGamma_eq_regularizedHGFun, ← Multiset.cons_zero, hL, hz]
  have hG := Gamma_ne_zero_of_re_pos ha
  field_simp

end Complex
