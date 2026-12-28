/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Laplace
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.MeasureTheory.Integral.DominatedConvergence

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

/-- For `Re a > 0` and every `w`, the Laplace integrand `e^{−t} t^{a−1} 𝐅(; a + 1; w t)` is
integrable on `(0, ∞)`: with `σ = Re a`, the integrals of the norms of the terms of its series are
`Γ(σ)` times the norms of the terms of the entire function `𝐅(σ; a + 1; ·)` at `w`. -/
private theorem integrableOn_exp_neg_mul_cpow_mul_regularizedHGFun_zero {a : ℂ} (ha : 0 < a.re)
    (w : ℂ) : IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
      regularizedHGFun 0 {a + 1} (w * t)) (Ioi 0) := by
  have hs (n : ℕ) : 0 < (a + n).re := by
    simpa using add_pos_of_pos_of_nonneg ha n.cast_nonneg
  refine TauCeti.integrable_of_hasSum_of_summable_integral_norm (G := fun (n : ℕ) (t : ℝ) =>
    regularizedHGFunCoeff 0 {a + 1} n * w ^ n * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a + n - 1)))
    (fun n => (GammaIntegral_convergent (hs n)).const_mul _) ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  · refine ((summable_norm_regularizedHGFun (a := {(a.re : ℂ)}) (b := {a + 1}) (by simp)
      w).mul_left (Real.Gamma a.re)).congr fun n => ?_
    simp only [norm_mul (regularizedHGFunCoeff 0 {a + 1} n * w ^ n), integral_const_mul]
    rw [integral_norm_exp_neg_mul_cpow (hs n), add_re, natCast_re,
      Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul
        (fun m => by linarith [m.cast_nonneg (α := ℝ)]),
      ← Multiset.cons_zero, regularizedHGFunCoeff_cons_left]
    simp only [norm_mul, norm_pow, ← ascPochhammer_eval_ofReal, norm_real,
      Real.norm_of_nonneg (ascPochhammer_pos n a.re ha).le]
    ring
  · refine ((hasSum_regularizedHGFun (by simp) (w * t)).mul_left
      ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1))).congr_fun fun n => ?_
    rw [show a + n - 1 = a - 1 + n by ring, cpow_add _ _ (ofReal_ne_zero.2 (ne_of_gt ht)),
      cpow_natCast, mul_pow]
    ring

/-- **Convergence of DLMF 8.6.2**: for `Re a > 0` and every `z`, the integrand
`e^{−t} t^{a/2−1} J_a(2√(zt))` is absolutely integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_cpow_mul_besselJ {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    IntegrableOn (fun t : ℝ =>
      cexp (-t) * (t : ℂ) ^ (a / 2 - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ))) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_exp_neg_mul_cpow_mul_regularizedHGFun_zero ha (-z)).const_mul (z ^ (a / 2)))
    (fun _ ht => (exp_neg_mul_cpow_mul_besselJ a z ht).symm) measurableSet_Ioi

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
