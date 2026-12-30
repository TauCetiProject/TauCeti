/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Laplace
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation

/-!
# Gaussian integrals of the Bessel function `J_ν`

For complex `ν`, `μ` with `Re (ν + μ) > 0`, `a`, `b` with `Re b > 0`, with `s = (ν + μ)/2`,

```text
∫₀^∞ J_ν(a t) e^{−b t²} t^{μ−1} dt = a^ν Γ(s) 𝐌(s, ν + 1, −a²/4b) / (2^{ν+1} b^s)
```

with the regularized Kummer function `𝐌` (DLMF 10.22.54, with `b = p²`). For `μ = ν + 2j + 2`
with a natural number `j` and `Re ν + j > −1`, Kummer's transformation turns this into the
Gaussian moments

```text
∫₀^∞ J_ν(a t) e^{−b t²} t^{ν+2j+1} dt = j! a^ν (2b)^{−(ν+1)} b^{−j} e^{−a²/4b} L_j^{(ν)}(a²/4b),
```

with the generalized Laguerre polynomial `L_j^{(ν)}`, and the case `j = 0` is Weber's first
exponential integral (DLMF 10.22.51),
`∫₀^∞ J_ν(a t) e^{−b t²} t^{ν+1} dt = a^ν (2b)^{−(ν+1)} e^{−a²/4b}` for `Re ν > −1`.

At zero, Mathlib gives `0^ν` and `J_ν(0)` the value `1` if `ν = 0` and `0` otherwise.

The substitution `u = t²` turns the first integral into the Laplace transform of
`₀𝐅₁(; ν + 1; −a²u/4)` against the weight `e^{−bu} u^{s−1}`, which is
`Γ(s) b^{−s} 𝐌(s, ν + 1, −a²/4b)`
(`TauCeti.integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi`). For the moments,
Kummer's transformation gives `e^{−a²/4b} 𝐌(−j, ν + 1, a²/4b)`, and the terminating series of
`Γ(ν + j + 1) 𝐌(−j, ν + 1, ·)` is `j! L_j^{(ν)}` (`Polynomial.factorial_mul_eval_laguerre`).

## Main results

* `Complex.integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_regularizedHGFun`: DLMF 10.22.54.
* `Complex.integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre`: the Gaussian moments of
  `J_ν`.
* `Complex.integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_add_one`: Weber's first exponential
  integral, DLMF 10.22.51.
* `Complex.integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow`: the integrand of DLMF 10.22.54
  is integrable on `(0, ∞)`.

## References

* NIST Digital Library of Mathematical Functions, equations 10.22.51 and 10.22.54,
  <https://dlmf.nist.gov/10.22.E51>, <https://dlmf.nist.gov/10.22.E54>.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §10.2.6 (14), p. 188 (the moments at `b = 1/2`, with `λ^ν` for the printed
  `λ^{−ν}`).
* B. Braams, `lean-DLMF`, file `DLMF/Bessel/Sonine.lean` (`sonine_integral`),
  <https://github.com/bjbraams/lean-DLMF>: the substitution `u = t²` follows that proof of
  DLMF 10.22.51. For the integral in Braams's `besselJ_gaussian_integral_complex`, we
  use Tau Ceti's Laplace theorem directly at rate `b`, avoiding a real rescaling.
  The moments correspond to Braams's
  `integral_laguerreExtended_besselJ` in `DLMF/OrthogonalPolynomials/Integrals/LaguerreHankel.lean`
  after the change of variable `u = t²`.
-/

public section

noncomputable section

open MeasureTheory Set Polynomial
open scoped Nat

namespace Complex

private def besselLaplaceIntegrand (ν b s z : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ (s - 1) * exp (-(b * u)) * regularizedHGFun 0 {ν + 1} (z * u)

/-- The substitution `u = t²` with the Jacobian of the square map. -/
private theorem besselJ_gaussian_integrand_eq {ν μ : ℂ} (a b : ℂ) {t : ℝ} (ht : 0 < t) :
    besselJ ν (a * t) * exp (-b * (t : ℂ) ^ 2) * (t : ℂ) ^ (μ - 1) =
      a ^ ν / 2 ^ (ν + 1) * (((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
        besselLaplaceIntegrand ν b ((ν + μ) / 2) (-a ^ 2 / 4) (t ^ (2 : ℝ))) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hpow : (t : ℂ) ^ ν * (t : ℂ) ^ (μ - 1) =
      t * ((t ^ 2 : ℝ) : ℂ) ^ ((ν + μ) / 2 - 1) := by
    rw [ofReal_mul_ofReal_sq_cpow ht, ← cpow_add _ _ ht0]
    congr 1
    ring
  have harg : -a ^ 2 / 4 * (t : ℂ) ^ 2 = -(a ^ 2 * (t : ℂ) ^ 2 / 4) := by ring
  simp only [besselLaplaceIntegrand, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, real_smul, ofReal_mul, ofReal_ofNat, ofReal_pow, harg, neg_mul]
  rw [besselJ_mul_ofReal ν a ht.le, besselJEntire_def, cpow_add _ _ two_ne_zero, cpow_one]
  push_cast at hpow ⊢
  rw [neg_div, ← div_div]
  linear_combination a ^ ν * (regularizedHGFun 0 {ν + 1} (-(a ^ 2 * (t : ℂ) ^ 2 / 4)) /
    2 ^ ν) * exp (-(b * (t : ℂ) ^ 2)) * hpow

/-- For complex `a`, `b` with `Re b > 0` and `Re (ν + μ) > 0`, the integrand of DLMF 10.22.54
is integrable on the positive half-line. -/
theorem integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow {ν μ : ℂ} (a : ℂ) {b : ℂ}
    (hb : 0 < b.re) (hνμ : 0 < (ν + μ).re) :
    IntegrableOn (fun t : ℝ ↦ besselJ ν (a * t) * exp (-b * (t : ℂ) ^ 2) * (t : ℂ) ^ (μ - 1))
      (Ioi 0) := by
  have hs : 0 < ((ν + μ) / 2).re := by rw [div_ofNat_re]; positivity
  have hi : IntegrableOn (besselLaplaceIntegrand ν b ((ν + μ) / 2) (-a ^ 2 / 4)) (Ioi 0) :=
    TauCeti.integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi
      (a := 0) (b := {ν + 1}) (z := -a ^ 2 / 4) (by simp) hs hb (by simp)
  have hsub := (integrableOn_Ioi_comp_rpow_iff _ (p := 2) two_ne_zero).2 hi
  rw [abs_of_pos two_pos] at hsub
  exact IntegrableOn.congr_fun (hsub.const_mul (a ^ ν / 2 ^ (ν + 1)))
    (fun _ ht ↦ (besselJ_gaussian_integrand_eq (ν := ν) (μ := μ) a b ht).symm) measurableSet_Ioi

/-- **The Gaussian integral of `J_ν` as a Kummer function** (DLMF 10.22.54, with `b = p²`): for
complex `ν`, `μ` with `Re (ν + μ) > 0`, `a`, `b` with `Re b > 0`, with `s = (ν + μ)/2`,
`∫₀^∞ J_ν(a t) e^{−b t²} t^{μ−1} dt = a^ν Γ(s) 𝐌(s, ν + 1, −a²/4b) / (2^{ν+1} b^s)`, with the
principal powers and the regularized Kummer function `𝐌`. -/
theorem integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_regularizedHGFun {ν μ : ℂ} (a : ℂ)
    {b : ℂ} (hb : 0 < b.re) (hνμ : 0 < (ν + μ).re) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * exp (-b * (t : ℂ) ^ 2) * (t : ℂ) ^ (μ - 1) =
      a ^ ν / (2 ^ (ν + 1) * b ^ ((ν + μ) / 2)) * Gamma ((ν + μ) / 2) *
        regularizedHGFun {(ν + μ) / 2} {ν + 1} (-a ^ 2 / (4 * b)) := by
  have hs : 0 < ((ν + μ) / 2).re := by rw [div_ofNat_re]; positivity
  have hL := TauCeti.integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi
    (a := 0) (b := {ν + 1}) (z := -a ^ 2 / 4) (by simp) hs hb (by simp)
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
      besselJ_gaussian_integrand_eq (ν := ν) (μ := μ) a b ht, integral_const_mul,
    integral_comp_rpow_Ioi_of_pos two_pos]
  unfold besselLaplaceIntegrand
  rw [hL, Multiset.cons_zero, div_div, cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem besselMoment_re_pos {ν : ℂ} {j : ℕ} (hνj : -1 < ν.re + j) :
    0 < (ν + (ν + 2 * j + 2)).re := by
  simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, zero_mul, sub_zero]
  linarith

/-- The Gaussian moment integrand of order `j` is integrable for `Re b > 0` and `Re ν + j > −1`. -/
theorem integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow_add_two_mul_natCast_add_one
    {ν : ℂ} (a : ℂ) {b : ℂ} (hb : 0 < b.re) {j : ℕ} (hνj : -1 < ν.re + j) :
    IntegrableOn (fun t : ℝ ↦ besselJ ν (a * t) * exp (-b * (t : ℂ) ^ 2) *
      (t : ℂ) ^ (ν + 2 * j + 1)) (Ioi 0) := by
  rw [show ν + 2 * j + 1 = ν + 2 * j + 2 - 1 by ring]
  exact integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow a hb (besselMoment_re_pos hνj)

/-- **The Gaussian moments of `J_ν`**: for `ν`, `a`, `b` with `Re b > 0` and `Re ν + j > −1`,
`∫₀^∞ J_ν(a t) e^{−b t²} t^{ν+2j+1} dt = j! a^ν (2b)^{−(ν+1)} b^{−j} e^{−a²/4b} L_j^{(ν)}(a²/4b)`,
with the principal powers. -/
theorem integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre {ν : ℂ} (a : ℂ) {b : ℂ}
    (hb : 0 < b.re) {j : ℕ} (hνj : -1 < ν.re + j) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * exp (-b * (t : ℂ) ^ 2) * (t : ℂ) ^ (ν + 2 * j + 1) =
      j ! * a ^ ν / ((2 * b) ^ (ν + 1) * b ^ j) * exp (-a ^ 2 / (4 * b)) *
        (laguerre ν j).eval (a ^ 2 / (4 * b)) := by
  have hb0 := ne_zero_of_re_pos hb
  have hs : (ν + (ν + 2 * j + 2)) / 2 = ν + 1 + j := by ring
  have hΓ : Gamma (ν + 1 + j) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_re, natCast_re]
    linarith)
  have hkummer (z : ℂ) : regularizedHGFun {ν + 1 + j} {ν + 1} z =
      exp z * regularizedHGFun {-(j : ℂ)} {ν + 1} (-z) := by
    rw [regularizedHGFun_singleton_eq_exp_mul, show ν + 1 - (ν + 1 + j) = -(j : ℂ) by ring]
  have hlag (z : ℂ) : regularizedHGFun {-(j : ℂ)} {ν + 1} z =
      (Gamma (ν + 1 + j))⁻¹ * (j ! * (laguerre ν j).eval z) := by
    rw [regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum, factorial_mul_eval_laguerre]
  rw [show ν + 2 * j + 1 = ν + 2 * j + 2 - 1 by ring,
    integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_regularizedHGFun a hb (besselMoment_re_pos hνj),
    hs, hkummer, hlag]
  simp only [neg_div, neg_neg, ofNat_mul_cpow, cpow_add (ν + 1) (j : ℂ) hb0, cpow_natCast]
  field_simp

/-- **Weber's first exponential integral** (DLMF 10.22.51, with `b = p²`): for complex `ν` with
`Re ν > −1`, `a`, `b` with `Re b > 0`,
`∫₀^∞ J_ν(a t) e^{−b t²} t^{ν+1} dt = a^ν (2b)^{−(ν+1)} e^{−a²/4b}`, with the principal powers. -/
theorem integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_add_one {ν : ℂ} (a : ℂ) {b : ℂ} (hb : 0 < b.re)
    (hν : -1 < ν.re) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * exp (-b * (t : ℂ) ^ 2) * (t : ℂ) ^ (ν + 1) =
      a ^ ν / (2 * b) ^ (ν + 1) * exp (-a ^ 2 / (4 * b)) := by
  simpa using integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre a hb (j := 0)
    (by simpa using hν)

end Complex
