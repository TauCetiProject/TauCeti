/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.KummerLaplace
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences

/-!
# The generalized exponential integral

This file defines the generalized exponential integral of complex order `p`,
`E_p(z) = z^{p−1} Γ(1 − p, z)` (DLMF 8.19.1), as the principal power times the principal upper
incomplete Gamma function `Complex.upperIncompleteGamma`, together with its continuation
`E_p(e^w)` to the logarithmic plane through `Complex.upperIncompleteGammaLog`. The exponential
integral `E₁ = Γ(0, ·)` and, through it, `Ein`, `Ei` and the sine and cosine integrals are
special cases.

## Main definitions

* `TauCeti.expIntegralE p z`: `E_p(z) = z^{p−1} Γ(1 − p, z)`. It is holomorphic on `slitPlane`;
  at `z = 0` it takes the value `0` for `p ≠ 1`, not the limit `1/(p − 1)` of DLMF 8.19.6.
* `TauCeti.expIntegralELog p w`: `E_p(e^w) = e^{(p−1)w} Γ(1 − p, e^w)` on the logarithmic plane,
  entire in `p` and in `w`.

## Main results

* `TauCeti.expIntegralE_eq_cpow_mul_integral`, `TauCeti.expIntegralE_ofReal`: DLMF 8.19.2, the
  integral `z^{p−1} ∫_z^∞ e^{−t} t^{−p} dt` along the horizontal ray from `z`;
* `TauCeti.expIntegralE_eq_integral`: DLMF 8.19.3, `E_p(z) = ∫₁^∞ e^{−zt} t^{−p} dt` for
  `Re z > 0`, and `TauCeti.expIntegralE_eq_exp_neg_mul_kummerLaplace`, its continuation to
  `slitPlane` by rotating the ray;
* `TauCeti.expIntegralE_eq_mul_integral_div_one_add`: DLMF 8.19.4 (equivalently 2.11.5),
  `E_p(z) = z^{p−1} e^{−z} Γ(p)⁻¹ ∫₀^∞ t^{p−1} e^{−zt}/(1 + t) dt` for `Re z > 0`, `Re p > 0`;
* `TauCeti.cpow_one_sub_mul_expIntegralE`: `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`, the
  identity behind DLMF 8.22.1;
* `TauCeti.expIntegralE_add_one`: the recurrence DLMF 8.19.12, `p E_{p+1}(z) + z E_p(z) = e^{−z}`;
* `TauCeti.hasDerivAt_expIntegralE`, `TauCeti.differentiableOn_expIntegralE`: DLMF 8.19.13,
  `E_p′ = −E_{p−1}` on `slitPlane`, and `TauCeti.differentiable_expIntegralE_left`: `E_p(z)` is
  entire in `p` for `z ∈ slitPlane`;
* `TauCeti.expIntegralELog_log`: `E_p(e^{log z}) = E_p(z)` on `slitPlane`;
* the special values `E₀(z) = e^{−z}/z`, `E₁(z) = Γ(0, z)`, `E₂(z) = e^{−z} − z E₁(z)`, and
  `TauCeti.expIntegralELog_one_add_two_pi_mul_I`, the monodromy `E₁(e^{w + 2πim}) = E₁(e^w) − 2πim`
  (DLMF 6.4.2).

## References

* NIST *Digital Library of Mathematical Functions*, §8.19, <https://dlmf.nist.gov/8.19>, and
  §2.11(ii).
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland and W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, (14.1.1)–(14.1.4).
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, Ex. 3.5.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The generalized exponential integral `E_p(z) = z^{p−1} Γ(1 − p, z)` (DLMF 8.19.1), with the
principal power and the principal upper incomplete Gamma function. It is holomorphic on
`slitPlane` (`TauCeti.differentiableOn_expIntegralE`) and entire in `p` there
(`TauCeti.differentiable_expIntegralE_left`). Off `slitPlane` its value is not the analytic
continuation: in particular `expIntegralE p 0 = 0` for `p ≠ 1`. -/
def expIntegralE (p z : ℂ) : ℂ :=
  z ^ (p - 1) * upperIncompleteGamma (1 - p) z

/-- The defining formula DLMF 8.19.1. -/
theorem expIntegralE_def (p z : ℂ) :
    expIntegralE p z = z ^ (p - 1) * upperIncompleteGamma (1 - p) z := (rfl)

/-- The generalized exponential integral on the logarithmic plane,
`E_p(e^w) = e^{(p−1)w} Γ(1 − p, e^w)`, with `Γ(1 − p, e^w)` the continuation
`Complex.upperIncompleteGammaLog`. It is entire in `p` and in `w`, and agrees with
`TauCeti.expIntegralE p z` at `w = log z` for `z ∈ slitPlane` (`TauCeti.expIntegralELog_log`). -/
def expIntegralELog (p w : ℂ) : ℂ :=
  cexp ((p - 1) * w) * upperIncompleteGammaLog (1 - p) w

/-- The defining formula of `TauCeti.expIntegralELog`. -/
theorem expIntegralELog_def (p w : ℂ) :
    expIntegralELog p w = cexp ((p - 1) * w) * upperIncompleteGammaLog (1 - p) w := (rfl)

/-! ### Integral representations -/

/-- **DLMF 8.19.2**: `E_p(z) = z^{p−1} ∫_z^∞ e^{−t} t^{−p} dt`, the integral taken along the
horizontal ray `z + t`, `t > 0`. This holds for every `z`; the integral converges absolutely for
`z ∈ slitPlane` (`Complex.integrableOn_upperIncompleteGamma_integrand`). -/
theorem expIntegralE_eq_cpow_mul_integral (p z : ℂ) :
    expIntegralE p z =
      z ^ (p - 1) * ∫ t in Ioi (0 : ℝ), (z + t) ^ (-p) * cexp (-(z + t)) := by
  rw [expIntegralE_def, upperIncompleteGamma_eq_integral, sub_sub_cancel_left]

/-- **DLMF 8.19.2** on the real axis: `E_p(x) = x^{p−1} ∫ₓ^∞ t^{−p} e^{−t} dt`. -/
theorem expIntegralE_ofReal (p : ℂ) (x : ℝ) :
    expIntegralE p x = (x : ℂ) ^ (p - 1) * ∫ t in Ioi x, (t : ℂ) ^ (-p) * cexp (-(t : ℂ)) := by
  rw [expIntegralE_def, upperIncompleteGamma_ofReal, sub_sub_cancel_left]

/-- On `slitPlane`, `E_p(z) = e^{−z} K(0, −p; z)`, where `Complex.kummerLaplace 0 (-p) z` is the
Laplace integral `∫₀^∞ e^{−zt} (1 + t)^{−p} dt` continued by rotating the ray. This is the
continuation of DLMF 8.19.3 (`TauCeti.expIntegralE_eq_integral`) to `slitPlane`. -/
theorem expIntegralE_eq_exp_neg_mul_kummerLaplace (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE p z = cexp (-z) * kummerLaplace 0 (-p) z := by
  have h := kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma (1 - p) hz
  rw [sub_sub_cancel_left, neg_sub] at h
  rw [h, expIntegralE_def, ← mul_assoc, ← mul_assoc, mul_comm (cexp (-z)), mul_assoc _ (cexp (-z)),
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **DLMF 8.19.3**: for `Re z > 0`, `E_p(z) = ∫₁^∞ e^{−zt} t^{−p} dt`. -/
theorem expIntegralE_eq_integral (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    expIntegralE p z = ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (-p) := by
  rw [expIntegralE_eq_exp_neg_mul_kummerLaplace p (mem_slitPlane_iff.2 (Or.inl hz)),
    kummerLaplace_eq_integral_of_re_pos 0 (-p) hz, ← integral_const_mul]
  -- substitute `t = 1 + s`, which maps `(0, ∞)` onto `(1, ∞)`
  have hshift := (measurePreserving_add_left volume (1 : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding
    (fun t : ℝ => cexp (-(z * t)) * (t : ℂ) ^ (-p)) (Ioi 1)
  rw [preimage_const_add_Ioi, sub_self] at hshift
  rw [← hshift]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [ofReal_add, ofReal_one, pow_zero, mul_one]
  rw [mul_add, mul_one, neg_add, Complex.exp_add, neg_mul, mul_assoc]

/-- For `Re p > 0` and `Re z > 0`, `(t, v) ↦ t^{p−1} e^{−zt} e^{−(1 + t)v}` is integrable on
`(0, ∞) × (0, ∞)`. -/
private theorem integrable_cpow_mul_exp_neg_mul_mul_exp_neg_one_add_mul {p z : ℂ} (hp : 0 < p.re)
    (hz : 0 < z.re) :
    Integrable (Function.uncurry fun t v : ℝ =>
        (t : ℂ) ^ (p - 1) * cexp (-(z * t)) * cexp (-((1 + t) * v)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  -- dominate by the product `‖t^{p−1} e^{−zt}‖ e^{−v}`
  have hg := ((integrableOn_cpow_mul_exp_neg_mul_Ioi hp hz).norm).mul_prod
    (integrableOn_exp_neg_Ioi 0)
  rw [Measure.prod_restrict] at hg ⊢
  refine hg.mono' ?_ (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    fun x hx => ?_)
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_)
      (measurableSet_Ioi.prod measurableSet_Ioi)
    have hx1 : ((x.1 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx.1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) (by fun_prop)
    exact (continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).cpow
      continuousAt_const hx1
  · obtain ⟨ht, hv⟩ := hx
    simp only [mem_Ioi] at ht hv
    simp only [Function.uncurry, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    simp only [neg_re, mul_re, add_re, one_re, ofReal_re, add_im, one_im, ofReal_im,
      add_zero, mul_zero, sub_zero]
    nlinarith

/-- For `Re p > 0` and `Re z > 0`,
`∫₀^∞ t^{p−1} e^{−zt}/(1 + t) dt = Γ(p) e^z Γ(1 − p, z)`. -/
private theorem integral_cpow_mul_exp_neg_mul_div_one_add {p z : ℂ} (hp : 0 < p.re)
    (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) =
      Gamma p * cexp z * upperIncompleteGamma (1 - p) z := by
  -- Write `1/(1 + t) = ∫₀^∞ e^{−(1 + t)v} dv`, exchange the order of integration, and recognize
  -- `Γ(p) ∫₀^∞ e^{−v} (z + v)^{−p} dv` as the ray integral of `Γ(1 − p, z)`.
  set F : ℝ → ℝ → ℂ := fun t v => (t : ℂ) ^ (p - 1) * cexp (-(z * t)) * cexp (-((1 + t) * v))
    with hF
  have hinv (t : ℝ) (ht : 0 ≤ t) :
      ∫ v in Ioi (0 : ℝ), cexp (-((1 + t) * v)) = (1 + (t : ℂ))⁻¹ := by
    have h := integral_exp_mul_complex_Ioi (a := -(1 + (t : ℂ))) (by simp; linarith) 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
    rw [h, neg_div, div_neg, neg_neg, one_div]
  -- the inner integral in `t` is the Gamma integral with rate `z + v`
  have hinner (v : ℝ) (hv : 0 < v) :
      ∫ t in Ioi (0 : ℝ), F t v = cexp (-(v : ℂ)) * (Gamma p * (z + v) ^ (-p)) := by
    have hzv : 0 < (z + v).re := by simp only [add_re, ofReal_re]; linarith
    rw [← integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hp hzv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hF]
    rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  calc ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t)
      = ∫ t in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F t v := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [hF]
        rw [integral_const_mul, hinv t (le_of_lt ht), div_eq_mul_inv]
    _ = ∫ v in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F t v := integral_integral_swap
          (integrable_cpow_mul_exp_neg_mul_mul_exp_neg_one_add_mul hp hz)
    _ = ∫ v in Ioi (0 : ℝ), Gamma p * ((z + v) ^ (-p) * cexp (-(v : ℂ))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        rw [hinner v hv]
        ring
    _ = Gamma p * cexp z * upperIncompleteGamma (1 - p) z := by
        rw [integral_const_mul, upperIncompleteGamma_def, sub_sub_cancel_left, ← mul_assoc,
          mul_assoc (Gamma p), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- **DLMF 8.19.4** (equivalently DLMF 2.11.5): for `Re z > 0` and `Re p > 0`,
`E_p(z) = z^{p−1} e^{−z} Γ(p)⁻¹ ∫₀^∞ t^{p−1} e^{−zt}/(1 + t) dt`. -/
theorem expIntegralE_eq_mul_integral_div_one_add {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    expIntegralE p z =
      z ^ (p - 1) * cexp (-z) / Gamma p *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) := by
  rw [integral_cpow_mul_exp_neg_mul_div_one_add hp hz, expIntegralE_def]
  have hG : Gamma p ≠ 0 := Gamma_ne_zero_of_re_pos hp
  have he : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp
  linear_combination (-(z ^ (p - 1) * upperIncompleteGamma (1 - p) z)) * he

/-- `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`; multiplied by `Γ(p)`, this is the terminant
identity DLMF 8.22.1, `Γ(p) z^{1−p} E_p(z) = Γ(p) Γ(1 − p, z)`. -/
theorem cpow_one_sub_mul_expIntegralE (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 - p) * expIntegralE p z = upperIncompleteGamma (1 - p) z := by
  rw [expIntegralE_def, ← mul_assoc, ← cpow_add _ _ hz, sub_add_sub_cancel', sub_self, cpow_zero,
    one_mul]

/-! ### Recurrence and holomorphy -/

/-- **DLMF 8.19.12**: `p E_{p+1}(z) + z E_p(z) = e^{−z}` on `slitPlane`. -/
theorem expIntegralE_add_one (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    p * expIntegralE (p + 1) z + z * expIntegralE p z = cexp (-z) := by
  have hz0 := slitPlane_ne_zero hz
  have hrec := upperIncompleteGamma_add_one hz (-p)
  rw [neg_add_eq_sub] at hrec
  have h₁ : z * z ^ (p - 1) = z ^ p := by
    nth_rw 1 [← cpow_one z]
    rw [← cpow_add _ _ hz0, add_sub_cancel]
  have h₂ : z ^ p * z ^ (-p) = 1 := by rw [← cpow_add _ _ hz0, add_neg_cancel, cpow_zero]
  rw [expIntegralE_def, expIntegralE_def, add_sub_cancel_right, sub_add_eq_sub_sub,
    sub_sub_cancel_left, ← mul_assoc z, h₁, hrec]
  linear_combination cexp (-z) * h₂

/-- **DLMF 8.19.12** at `p = 1`: `E₂(z) = e^{−z} − z E₁(z)` on `slitPlane`. -/
theorem expIntegralE_two_left {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE 2 z = cexp (-z) - z * expIntegralE 1 z := by
  have h := expIntegralE_add_one 1 hz
  norm_num at h
  linear_combination h

/-- **DLMF 8.19.13**: on `slitPlane`, `E_p′(z) = −E_{p−1}(z)`. -/
theorem hasDerivAt_expIntegralE (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (expIntegralE p) (-expIntegralE (p - 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := ((hasDerivAt_id z).cpow_const (c := p - 1) hz).mul
    (hasDerivAt_upperIncompleteGamma hz (1 - p))
  -- `Γ(2 − p, z) = (1 − p) Γ(1 − p, z) + z^{1−p} e^{−z}`, DLMF 8.8.2
  have hrec := upperIncompleteGamma_add_one hz (1 - p)
  have h₁ : z ^ (p - 1) * z ^ (1 - p - 1) = z ^ (p - 1 - 1) * z ^ (1 - p) := by
    rw [← cpow_add _ _ hz0, ← cpow_add _ _ hz0]
    ring_nf
  refine h.congr_deriv ?_
  rw [expIntegralE_def, show (1 : ℂ) - (p - 1) = 1 - p + 1 by ring, hrec]
  simp only [id_eq, mul_one]
  linear_combination (-cexp (-z)) * h₁

/-- **DLMF 8.19.13** for `deriv`: `E_p′(z) = −E_{p−1}(z)` on `slitPlane`. -/
@[simp]
theorem deriv_expIntegralE (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (expIntegralE p) z = -expIntegralE (p - 1) z :=
  (hasDerivAt_expIntegralE p hz).deriv

/-- `E_p` is holomorphic on `slitPlane`. -/
theorem differentiableOn_expIntegralE (p : ℂ) :
    DifferentiableOn ℂ (expIntegralE p) slitPlane := fun _ hz =>
  (hasDerivAt_expIntegralE p hz).differentiableAt.differentiableWithinAt

/-- For `z ∈ slitPlane`, `p ↦ E_p(z)` is entire. -/
theorem differentiable_expIntegralE_left {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ fun p => expIntegralE p z := fun p =>
  ((differentiableAt_id.sub_const 1).const_cpow (Or.inl (slitPlane_ne_zero hz))).mul
    ((differentiable_upperIncompleteGamma_left hz).comp (differentiable_id.const_sub 1) p)

/-! ### The logarithmic plane -/

/-- On the principal sheet, `E_p(e^{log z}) = E_p(z)` for `z ∈ slitPlane`. -/
theorem expIntegralELog_log (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralELog p (log z) = expIntegralE p z := by
  rw [expIntegralELog_def, upperIncompleteGammaLog_log hz, expIntegralE_def,
    cpow_def_of_ne_zero (slitPlane_ne_zero hz), mul_comm (log z)]

/-- On the positive axis, `E_p(e^{ln x}) = E_p(x)`. -/
theorem expIntegralELog_ofReal_log (p : ℂ) {x : ℝ} (hx : 0 < x) :
    expIntegralELog p (Real.log x) = expIntegralE p x := by
  rw [ofReal_log hx.le, expIntegralELog_log p (ofReal_mem_slitPlane.2 hx)]

/-- `w ↦ E_p(e^w)` is entire. -/
theorem differentiable_expIntegralELog (p : ℂ) : Differentiable ℂ (expIntegralELog p) := by
  have := differentiable_upperIncompleteGammaLog (1 - p)
  unfold expIntegralELog
  fun_prop

/-- `p ↦ E_p(e^w)` is entire. -/
theorem differentiable_expIntegralELog_left (w : ℂ) :
    Differentiable ℂ fun p => expIntegralELog p w := fun p =>
  ((differentiableAt_id.sub_const 1).mul_const w).cexp.mul
    ((differentiable_upperIncompleteGammaLog_left w).comp (differentiable_id.const_sub 1) p)

/-- The monodromy of `E₁` (DLMF 6.4.2, the case `p = 1` of DLMF 8.19.18):
`E₁(e^{w + 2πim}) = E₁(e^w) − 2πim`. -/
theorem expIntegralELog_one_add_two_pi_mul_I (w : ℂ) (m : ℤ) :
    expIntegralELog 1 (w + 2 * π * I * m) = expIntegralELog 1 w - 2 * π * I * m := by
  have h := upperIncompleteGammaLog_neg_natCast_add_two_pi_mul_I 0 w m
  simp only [Nat.cast_zero, neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one] at h
  simp [expIntegralELog_def, h]

/-! ### Special values -/

/-- `E₀(z) = e^{−z}/z`, DLMF 8.19.5 at `n = 0`. -/
@[simp]
theorem expIntegralE_zero_left (z : ℂ) : expIntegralE 0 z = cexp (-z) / z := by
  rw [expIntegralE_def, zero_sub, sub_zero, cpow_neg_one, upperIncompleteGamma_one_left,
    inv_mul_eq_div]

/-- `E₁(z) = Γ(0, z)`. -/
theorem expIntegralE_one_left (z : ℂ) : expIntegralE 1 z = upperIncompleteGamma 0 z := by
  rw [expIntegralE_def, sub_self, cpow_zero, one_mul]

/-- The junk value `E_p(0) = 0` for `p ≠ 1`; DLMF's value `1/(p − 1)` for `Re p > 1` is the limit
of `E_p` at `0`, not its value there. -/
@[simp]
theorem expIntegralE_zero_right {p : ℂ} (hp : p ≠ 1) : expIntegralE p 0 = 0 := by
  rw [expIntegralE_def, zero_cpow (sub_ne_zero.2 hp), zero_mul]

/-- `E₀(e^w) = e^{−w} e^{−e^w}` on the whole logarithmic plane. -/
@[simp]
theorem expIntegralELog_zero_left (w : ℂ) : expIntegralELog 0 w = cexp (-w) * cexp (-cexp w) := by
  rw [expIntegralELog_def, zero_sub, sub_zero, upperIncompleteGammaLog_one_left, neg_one_mul]

end TauCeti
