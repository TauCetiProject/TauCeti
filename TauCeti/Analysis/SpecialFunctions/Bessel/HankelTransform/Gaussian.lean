/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Bound
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Laplace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation

/-!
# Gaussian integrals of the Bessel function `J_ν`

For complex `ν`, `μ` with `Re (ν + μ) > 0`, complex `a` and real `b > 0`, with `s = (ν + μ)/2`,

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

The substitution `u = b t²` turns the first integral into the Laplace transform of
`₀𝐅₁(; ν + 1; ·)` against the Gamma weight `e^{−u} u^{s−1}`, which is
`Γ(s) 𝐌(s, ν + 1, −a²/4b)` (`Complex.regularizedHGFun_cons_eq_laplace`). For the moments,
Kummer's transformation gives `e^{−a²/4b} 𝐌(−j, ν + 1, a²/4b)`, and the terminating series of
`Γ(ν + j + 1) 𝐌(−j, ν + 1, ·)` is `j! L_j^{(ν)}` (`Polynomial.factorial_mul_eval_laguerre`).

## Main results

* `Complex.integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_regularizedHGFun`: DLMF 10.22.54.
* `Complex.integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre`: the Gaussian moments of
  `J_ν`.
* `Complex.integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_add_one`: Weber's first exponential
  integral, DLMF 10.22.51.
* `Complex.integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow`: for real `a`, the integrand of the
  moments is integrable on `(0, ∞)`.

## References

* NIST Digital Library of Mathematical Functions, equations 10.22.51 and 10.22.54,
  <https://dlmf.nist.gov/10.22.E51>, <https://dlmf.nist.gov/10.22.E54>.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §10.2.6 (14), p. 188 (the moments at `b = 1/2`, with `λ^ν` for the printed
  `λ^{−ν}`).
* B. Braams, `lean-DLMF`, file `DLMF/Bessel/Sonine.lean` (`sonine_integral`),
  <https://github.com/bjbraams/lean-DLMF>: the substitution `u = t²` follows that proof of
  DLMF 10.22.51.
-/

public section

noncomputable section

open MeasureTheory Set Polynomial
open scoped Nat

namespace Complex

/-- For real `a`, real `b > 0` and `Re ν + j > −1`, the integrand `J_ν(a t) e^{−b t²} t^{ν+2j+1}`
of the Gaussian moments of `J_ν` is integrable on `(0, ∞)`. -/
theorem integrableOn_besselJ_mul_exp_neg_mul_sq_mul_cpow {ν : ℂ} (a : ℝ) {b : ℝ} (hb : 0 < b)
    {j : ℕ} (hνj : -1 < ν.re + j) :
    IntegrableOn (fun t : ℝ ↦ besselJ ν (a * t) * Real.exp (-b * t ^ 2) * (t : ℂ) ^ (ν + 2 * j + 1))
      (Ioi 0) := by
  obtain ⟨M, C, hE⟩ := TauCeti.exists_norm_besselJEntire_sq_le ν
  set r := -(ν.re + 1 / 2)
  -- The dominating function, from `J_ν(at) = a^ν t^ν E_ν((|a| t)²)` and the growth of `E_ν`.
  have hg : IntegrableOn (fun t : ℝ ↦ ‖(a : ℂ) ^ ν‖ *
      (M * (t ^ (2 * ν.re + 2 * j + 1) * Real.exp (-b * t ^ 2)) +
        C * |a| ^ r * (t ^ (ν.re + 2 * j + 1 / 2) * Real.exp (-b * t ^ 2)))) (Ioi 0) :=
    (((integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith)).const_mul M).add
      ((integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith)).const_mul _)).const_mul _
  refine hg.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall
    fun t (ht : 0 < t) ↦ ?_))
  have hat : (a : ℂ) ^ 2 * (t : ℂ) ^ 2 = ((|a| * t : ℝ) : ℂ) ^ 2 := by
    rw [ofReal_mul, mul_pow, ← ofReal_pow |a| 2, sq_abs, ofReal_pow]
  have hbound := hE (|a| * t) (by positivity)
  rw [Real.mul_rpow (abs_nonneg a) ht.le] at hbound
  rw [besselJ_mul_ofReal ν a ht.le, hat, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_cpow_eq_rpow_re_of_pos ht, norm_cpow_eq_rpow_re_of_pos ht, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, one_re, mul_zero,
    sub_zero]
  -- Collect the powers of `t`.
  have h1 : t ^ ν.re * t ^ (ν.re + 2 * j + 1) = t ^ (2 * ν.re + 2 * j + 1) := by
    rw [← Real.rpow_add ht]
    ring_nf
  have h2 : t ^ ν.re * t ^ r * t ^ (ν.re + 2 * j + 1) = t ^ (ν.re + 2 * j + 1 / 2) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    simp only [r]
    ring
  calc ‖(a : ℂ) ^ ν‖ * t ^ ν.re * ‖besselJEntire ν (((|a| * t : ℝ) : ℂ) ^ 2)‖ *
        Real.exp (-b * t ^ 2) * t ^ (ν.re + 2 * j + 1)
      ≤ ‖(a : ℂ) ^ ν‖ * t ^ ν.re * (M + C * (|a| ^ r * t ^ r)) *
          Real.exp (-b * t ^ 2) * t ^ (ν.re + 2 * j + 1) := by
        gcongr
    _ = _ := by
        rw [← h1, ← h2]
        ring

/-- **The Gaussian integral of `J_ν` as a Kummer function** (DLMF 10.22.54, with `b = p²`): for
complex `ν`, `μ` with `Re (ν + μ) > 0`, complex `a` and real `b > 0`, with `s = (ν + μ)/2`,
`∫₀^∞ J_ν(a t) e^{−b t²} t^{μ−1} dt = a^ν Γ(s) 𝐌(s, ν + 1, −a²/4b) / (2^{ν+1} b^s)`, with the
principal powers and the regularized Kummer function `𝐌`. -/
theorem integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_regularizedHGFun {ν μ : ℂ} (a : ℂ)
    {b : ℝ} (hb : 0 < b) (hνμ : 0 < (ν + μ).re) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * Real.exp (-b * t ^ 2) * (t : ℂ) ^ (μ - 1) =
      a ^ ν / (2 ^ (ν + 1) * b ^ ((ν + μ) / 2)) * Gamma ((ν + μ) / 2) *
        regularizedHGFun {(ν + μ) / 2} {ν + 1} (-a ^ 2 / (4 * b)) := by
  set z : ℂ := -a ^ 2 / (4 * b)
  set s : ℂ := (ν + μ) / 2
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hs : 0 < s.re := by simp only [s, div_ofNat_re]; linarith
  -- The Laplace integrand of `₀𝐅₁(; ν + 1; ·)` against the Gamma weight `e^{−u} u^{s−1}`.
  set h : ℝ → ℂ := fun u ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1) *
    regularizedHGFun 0 {ν + 1} (z * u)
  have hL : ∫ u in Ioi (0 : ℝ), h u = Gamma s * regularizedHGFun {s} {ν + 1} z := by
    have := regularizedHGFun_cons_eq_laplace (a := 0) (b := {ν + 1}) (by simp) hs (z := z)
      (by simp)
    rw [Multiset.cons_zero] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ (Gamma_ne_zero_of_re_pos hs), one_mul]
  -- Pointwise, the integrand is `a^ν / (2^{ν+1} b^{s−1})` times `2t h(b t²)`.
  have hpoint (t : ℝ) (ht : 0 < t) :
      besselJ ν (a * t) * Real.exp (-b * t ^ 2) * (t : ℂ) ^ (μ - 1) =
        a ^ ν / (2 ^ ν * 2 * (b : ℂ) ^ (s - 1)) *
          (((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • h (b * t ^ (2 : ℝ))) := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hpow : (t : ℂ) ^ ν * (t : ℂ) ^ (μ - 1) = t * ((t ^ 2 : ℝ) : ℂ) ^ (s - 1) := by
      rw [← Real.rpow_two, ← cpow_mul_ofReal_nonneg ht.le, ← cpow_add _ _ ht0,
        show ν + (μ - 1) = ((2 : ℝ) : ℂ) * (s - 1) + 1 by push_cast [s]; ring,
        cpow_add _ _ ht0, cpow_one, mul_comm]
    have harg : z * ((b * t ^ 2 : ℝ) : ℂ) = -(a ^ 2 * (t : ℂ) ^ 2) / 4 := by
      simp only [z]
      push_cast
      field_simp
    have h2 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
    have hbs : (b : ℂ) ^ (s - 1) ≠ 0 := by simp [cpow_eq_zero_iff, hb0]
    simp only [h, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, real_smul]
    rw [besselJ_mul_ofReal ν a ht.le, besselJEntire_def, harg, ofReal_mul (b : ℝ),
      ofReal_mul_cpow hb.le, ← neg_mul]
    push_cast at hpow ⊢
    field_simp
    linear_combination a ^ ν * regularizedHGFun 0 {ν + 1} (-(a ^ 2 * (t : ℂ) ^ 2 / 4)) * hpow
  -- The substitution `u = b t²`.
  have hsub : ∫ t in Ioi (0 : ℝ), ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • h (b * t ^ (2 : ℝ)) =
      (b : ℂ)⁻¹ * ∫ u in Ioi (0 : ℝ), h u := by
    rw [integral_comp_rpow_Ioi_of_pos (g := fun v ↦ h (b * v)) two_pos,
      integral_comp_mul_left_Ioi h 0 hb, mul_zero, real_smul, ofReal_inv]
  have h2 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  have hbs : (b : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hb0]
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul, hsub, hL,
    cpow_sub _ _ hb0, cpow_add _ _ two_ne_zero, cpow_one, cpow_one]
  field_simp

/-- **The Gaussian moments of `J_ν`**: for complex `ν` and `a`, real `b > 0` and `Re ν + j > −1`,
`∫₀^∞ J_ν(a t) e^{−b t²} t^{ν+2j+1} dt = j! a^ν (2b)^{−(ν+1)} b^{−j} e^{−a²/4b} L_j^{(ν)}(a²/4b)`,
with the principal powers. -/
theorem integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre {ν : ℂ} (a : ℂ) {b : ℝ}
    (hb : 0 < b) {j : ℕ} (hνj : -1 < ν.re + j) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * Real.exp (-b * t ^ 2) * (t : ℂ) ^ (ν + 2 * j + 1) =
      j ! * a ^ ν / ((2 * b) ^ (ν + 1) * b ^ j) * exp (-a ^ 2 / (4 * b)) *
        (laguerre ν j).eval (a ^ 2 / (4 * b)) := by
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hs : (ν + (ν + 2 * j + 2)) / 2 = ν + 1 + j := by ring
  have hΓ : Gamma (ν + 1 + j) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_re, natCast_re]
    linarith)
  -- Kummer's transformation and the terminating series of `𝐌(−j, ν + 1, ·)`.
  rw [show ν + 2 * j + 1 = ν + 2 * j + 2 - 1 by ring,
    integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_regularizedHGFun a hb (by
      simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, zero_mul, sub_zero]
      linarith),
    hs, regularizedHGFun_singleton_eq_exp_mul, show ν + 1 - (ν + 1 + j) = -(j : ℂ) by ring,
    regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum, ← factorial_mul_eval_laguerre,
    neg_div, neg_neg]
  have h2 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  have hbν : (b : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff, hb0]
  rw [ofNat_mul_cpow, cpow_add _ _ two_ne_zero, cpow_one, cpow_add _ _ hb0, cpow_natCast,
    cpow_add _ _ hb0, cpow_one]
  field_simp

/-- **Weber's first exponential integral** (DLMF 10.22.51, with `b = p²`): for complex `ν` with
`Re ν > −1`, complex `a` and real `b > 0`,
`∫₀^∞ J_ν(a t) e^{−b t²} t^{ν+1} dt = a^ν (2b)^{−(ν+1)} e^{−a²/4b}`, with the principal powers. -/
theorem integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_add_one {ν : ℂ} (a : ℂ) {b : ℝ} (hb : 0 < b)
    (hν : -1 < ν.re) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * Real.exp (-b * t ^ 2) * (t : ℂ) ^ (ν + 1) =
      a ^ ν / (2 * b) ^ (ν + 1) * exp (-a ^ 2 / (4 * b)) := by
  simpa using integral_besselJ_mul_exp_neg_mul_sq_mul_cpow_eq_laguerre a hb (j := 0)
    (by simpa using hν)

end Complex
