/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Laplace integrals of the kernel `t^{a - 1} / (1 + t²)` along rotated rays

For `Re a > 0` the Laplace integral

`∫₀^{∞ e^{iθ}} e^{-z t} t^{a - 1} / (1 + t²) dt`

may be taken along every ray with `|θ| < π / 2`, which avoids the poles at `t = ±i`; it converges
for `|arg z + θ| < π / 2`. The auxiliary functions of the Fresnel integrals and of the sine and
cosine integrals are integrals of this kind (DLMF 7.7.10–7.7.11 and 6.7.13–6.7.14). As in
`TauCeti.rayLaplace`, `z = exp ζ` is given by its logarithmic coordinate `ζ`.

The finite geometric series for `1 / (1 + t²)` gives the large-`z` expansion
`∑ (-1)^m Γ(a + 2 m) z^{-a - 2 m}` with an exact remainder: up to sign, it is the same integral with
`a + 2 n` in place of `a`. For real `a > 0` the integral is bounded by a multiple of the leading
term `Γ(a) z^{-a}`, and on the ray `θ = -arg z` the constant is `1` for `|arg z| ≤ π / 4` and
`1 / sin (2 |arg z|)` for `π / 4 ≤ |arg z| < π / 2`.

## Main results

* `TauCeti.integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq`: the integral converges.
* `TauCeti.rayLaplace_cpow_div_one_add_sq_eq_sum_add`: the expansion with its exact remainder.
* `TauCeti.rayLaplace_cpow_div_one_add_mul_sign_mul_I`: for `s = ±1`, the integral of
  `t^{a - 1} / (1 + s i t)` in terms of those of `t^{a - 1} / (1 + t²)` and `t^a / (1 + t²)`.
* `TauCeti.norm_rayLaplace_cpow_div_one_add_sq_le`: the bound along a ray.
* `TauCeti.norm_rayLaplace_cpow_div_one_add_sq_sub_sum_le`: the remainder of the expansion along a
  ray is bounded in the same way by the first neglected term.
* `TauCeti.norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le`,
  `TauCeti.norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le_div_abs_sin`: on the ray
  `θ = -arg z` the constant is `1` for `|arg z| ≤ π / 4`, and `1 / |sin (2 arg z)|` for
  `0 < |arg z| < π / 2`.
* `TauCeti.norm_rayLaplace_neg_im_div_two_cpow_div_one_add_sq_sub_sum_le`: on the ray
  `θ = -arg z / 2` the constant is uniform in the sector `|arg z| ≤ π - δ`.
* `TauCeti.Gamma_natCast_add_one_mul_cexp_neg_mul_log`: for integer `a = k + 1` the terms of the
  expansion are `k! / z^{k + 1}`.
* `TauCeti.norm_integral_cexp_neg_mul_smul_pow_mul_inv_sq_add_one_sub_le`: for `x > 0`,
  `∫₀^∞ e^{-x t} tⁿ / (t² + 1) dt` differs from `n! / x^{n + 1}` by at most `(n + 2)! / x^{n + 3}`.
* `TauCeti.tendsto_pow_mul_integral_cexp_neg_mul_smul_pow_mul_inv_sq_add_one_atTop`:
  `x^{n + 1} ∫₀^∞ e^{-x t} tⁿ / (t² + 1) dt → n!` as `x → +∞`.

On the positive real ray, the weight `1/(t² + 1)` gives absolute convergence for `Re z ≥ 0`.
For `t/(t² + 1)`, integration by parts gives convergence even on the imaginary axis away
from zero (`TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one`).

## References

* *NIST Digital Library of Mathematical Functions*, 6.12(ii) and 7.12(ii), where this expansion and
  these bounds appear for `a = 1, 2` and `a = 1/2, 3/2`, <https://dlmf.nist.gov/6.12.ii>,
  <https://dlmf.nist.gov/7.12.ii>.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- On the ray `arg t = θ` the square of `t = r e^{iθ}` lies on the ray `2θ`. -/
private theorem one_add_ofReal_mul_exp_sq (θ r : ℝ) :
    1 + (r * cexp (θ * I)) ^ 2 = 1 + ((r ^ 2 : ℝ) : ℂ) * cexp ((2 * θ : ℝ) * I) := by
  rw [mul_pow, ← exp_natCast_mul]
  push_cast
  ring_nf

/-- On a ray `|θ| < π / 2` the denominator `1 + t²` stays away from `0`. -/
private theorem exists_pos_le_norm_one_add_sq {θ : ℝ} (hθ : |θ| < π / 2) :
    ∃ c > 0, ∀ r : ℝ, c ≤ ‖1 + (r * cexp (θ * I)) ^ 2‖ := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_norm_one_add_ofReal_mul_exp_mul_I (φ := 2 * θ)
    (by rw [abs_mul, abs_two]; linarith)
  exact ⟨c, hc, fun r => one_add_ofReal_mul_exp_sq θ r ▸ h _ (sq_nonneg r)⟩

/-- **Convergence along a ray.** For `Re a > 0`, `|θ| < π / 2` and `Re w > 0`, the integrand
`e^{-w r} q (r e^{iθ})` of `TauCeti.rayLaplace`, with `q (t) = t^{a - 1} / (1 + t²)`, is absolutely
integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq {a : ℂ} (ha : 0 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 2) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ => cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) / (1 + (r * cexp (θ * I)) ^ 2))) (Ioi 0) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_norm_one_add_sq hθ
  refine ((integrableOn_cexp_neg_mul_smul_ray_cpow ha θ hw).norm.const_mul c⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun r => ?_)
  rw [norm_smul, norm_div, norm_smul, div_eq_inv_mul, mul_left_comm]
  gcongr
  exact hbound r

/-- **Splitting the kernel `t^{a - 1} / (1 + s i t)`.** For a sign `s = ±1`,
`1 / (1 + s i t) = (1 - s i t) / (1 + t²)`. So for `Re a > 0` and a ray `|θ| < π / 2` with
`|Im ζ + θ| < π / 2`, the Laplace integral of `t^{a - 1} / (1 + s i t)` is that of
`t^{a - 1} / (1 + t²)` minus `s i` times the same integral with `a + 1` in place of `a`. -/
theorem rayLaplace_cpow_div_one_add_mul_sign_mul_I {a : ℂ} (ha : 0 < a.re) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {θ : ℝ} (hθ : |θ| < π / 2) {ζ : ℂ} (hζ : |ζ.im + θ| < π / 2) :
    rayLaplace (fun t => t ^ (a - 1) / (1 + t * (s * I))) θ ζ =
      rayLaplace (fun t => t ^ (a - 1) / (1 + t ^ 2)) θ ζ -
        s * I * rayLaplace (fun t => t ^ (a + 1 - 1) / (1 + t ^ 2)) θ ζ := by
  have hj : (s * I : ℂ) ^ 2 = -1 := sign_mul_I_sq (by exact_mod_cast hs)
  have hw : 0 < (cexp (ζ + θ * I)).re := re_exp_pos_of_abs_im_lt (by simpa using hζ)
  have hG := integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq (a := a + 1)
    (by rw [add_re, one_re]; positivity) hθ hw
  rw [← smul_eq_mul (s * I : ℂ), ← rayLaplace_const_smul,
    ← rayLaplace_sub (integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq ha hθ hw)
      ((hG.smul (s * I : ℂ)).congr (.of_forall fun r => by
        simp only [Pi.smul_apply, smul_comm (s * I : ℂ)]))]
  refine rayLaplace_congr (fun r hr => ?_) ζ
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_norm_one_add_sq hθ
  have h₁ : 1 + (r * cexp (θ * I)) ^ 2 ≠ 0 := norm_pos_iff.1 (hc.trans_le (hbound r))
  have h₂ : r * cexp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  generalize r * cexp (θ * I) = t at h₁ h₂ ⊢
  have hfac : 1 + t ^ 2 = (1 + t * (s * I)) * (1 - t * (s * I)) := by
    linear_combination t ^ 2 * hj
  have h₃ : 1 + t * (s * I) ≠ 0 := left_ne_zero_of_mul (hfac ▸ h₁)
  rw [add_sub_right_comm, cpow_add _ _ h₂, cpow_one, ← mul_div_assoc, ← sub_div,
    div_eq_div_iff h₃ h₁, hfac]
  ring

/-- One step of the expansion: `1 / (1 + t²) = 1 - t² / (1 + t²)`. -/
private theorem rayLaplace_cpow_div_one_add_sq_eq_sub {a : ℂ} (ha : 0 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 2) {ζ : ℂ} (hζ : |ζ.im + θ| < π / 2) :
    rayLaplace (fun t => t ^ (a - 1) / (1 + t ^ 2)) θ ζ =
      Gamma a * cexp (-(a * ζ)) -
        rayLaplace (fun t => t ^ (a + 2 - 1) / (1 + t ^ 2)) θ ζ := by
  have hw : 0 < (cexp (ζ + θ * I)).re := re_exp_pos_of_abs_im_lt (by simpa using hζ)
  have hθ' : θ ∈ Ioc (-π) π := by
    constructor <;> linarith [(abs_lt.1 hθ).1, (abs_lt.1 hθ).2, Real.pi_pos]
  rw [← rayLaplace_cpow_sub_one ha hθ' hζ,
    ← rayLaplace_sub (integrableOn_cexp_neg_mul_smul_ray_cpow ha θ hw)
      (integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq
        (by rw [add_re, re_ofNat]; positivity) hθ hw)]
  refine rayLaplace_congr (fun r hr => ?_) ζ
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_norm_one_add_sq hθ
  have h₁ : 1 + (r * cexp (θ * I)) ^ 2 ≠ 0 := norm_pos_iff.1 (hc.trans_le (hbound r))
  have h₂ : r * cexp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)
  rw [Pi.sub_apply, add_sub_right_comm, cpow_add _ _ h₂, cpow_ofNat, eq_sub_iff_add_eq, ← add_div,
    div_eq_iff h₁]
  ring

/-- **The expansion with its exact remainder.** For `Re a > 0`, `|θ| < π / 2` and
`|Im ζ + θ| < π / 2`, the Laplace integral of `t^{a - 1} / (1 + t²)` along the ray `θ` at `z = e^ζ`
is `∑_{m < n} (-1)^m Γ(a + 2 m) z^{-a - 2 m}` plus `(-1)^n` times the integral with `a + 2 n` in
place of `a`. -/
theorem rayLaplace_cpow_div_one_add_sq_eq_sum_add {a : ℂ} (ha : 0 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 2) {ζ : ℂ} (hζ : |ζ.im + θ| < π / 2) (n : ℕ) :
    rayLaplace (fun t => t ^ (a - 1) / (1 + t ^ 2)) θ ζ =
      ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma (a + 2 * m) * cexp (-((a + 2 * m) * ζ))) +
        (-1) ^ n * rayLaplace (fun t => t ^ (a + 2 * n - 1) / (1 + t ^ 2)) θ ζ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < (a + 2 * n).re := by
      rw [add_re, ← ofReal_natCast, ← ofReal_ofNat, ← ofReal_mul, ofReal_re]
      positivity
    have hstep : a + 2 * (n + 1 : ℕ) = a + 2 * n + 2 := by push_cast; ring
    rw [ih, Finset.sum_range_succ, rayLaplace_cpow_div_one_add_sq_eq_sub hn hθ hζ, hstep]
    ring

/-- **The bound along a ray.** Let `a > 0` be real, `0 < δ < π`, `2 |θ| ≤ π - δ` and
`|Im ζ + θ| < π / 2`. The Laplace integral of `t^{a - 1} / (1 + t²)` along the ray `θ` at `z = e^ζ`
is at most `cos (Im ζ + θ)^{-a} / sin δ` times the leading term `Γ(a) z^{-a}` of its expansion. -/
theorem norm_rayLaplace_cpow_div_one_add_sq_le {a : ℝ} (ha : 0 < a) {θ δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ < π) (hθ : 2 * |θ| ≤ π - δ) {ζ : ℂ} (hζ : |ζ.im + θ| < π / 2) :
    ‖rayLaplace (fun t => t ^ ((a : ℂ) - 1) / (1 + t ^ 2)) θ ζ‖ ≤
      (Real.sin δ)⁻¹ * Real.cos (ζ.im + θ) ^ (-a) * ‖Gamma a * cexp (-(a * ζ))‖ := by
  have hcos : 0 < Real.cos (ζ.im + θ) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hζ)
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ₀ hδ
  have hre : (cexp (ζ + θ * I)).re = Real.exp ζ.re * Real.cos (ζ.im + θ) := by simp [exp_re]
  have hw : 0 < Real.exp ζ.re * Real.cos (ζ.im + θ) := mul_pos (Real.exp_pos _) hcos
  have hintegrable : IntegrableOn (fun r : ℝ => r ^ (a - 1) *
      Real.exp (-(Real.exp ζ.re * Real.cos (ζ.im + θ) * r))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (p := 1) (by linarith) one_pos hw
  rw [rayLaplace_def, norm_smul, norm_exp_ofReal_mul_I, one_mul]
  refine (norm_integral_le_of_norm_le (hintegrable.const_mul (Real.sin δ)⁻¹) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hpow : ‖((r : ℂ) * cexp (θ * I)) ^ ((a : ℂ) - 1)‖ = r ^ (a - 1) := by
      rw [← ofReal_one, ← ofReal_sub, norm_cpow_real, norm_ofReal_mul_exp_mul_I hr.le]
    have hden : Real.sin δ ≤ ‖1 + (r * cexp (θ * I)) ^ 2‖ := by
      rw [one_add_ofReal_mul_exp_sq]
      exact sin_le_norm_one_add_ofReal_mul_exp_mul_I hδ₀.le (by rwa [abs_mul, abs_two])
        (sq_nonneg r)
    simp only [norm_smul, norm_div, hpow, norm_exp, neg_re, re_mul_ofReal, hre]
    calc Real.exp (-(Real.exp ζ.re * Real.cos (ζ.im + θ) * r)) *
          (r ^ (a - 1) / ‖1 + (r * cexp (θ * I)) ^ 2‖)
        ≤ Real.exp (-(Real.exp ζ.re * Real.cos (ζ.im + θ) * r)) *
            (r ^ (a - 1) / Real.sin δ) := by gcongr
      _ = _ := by ring
  · have hΓ : ‖Gamma (a : ℂ)‖ = Real.Gamma a := by
      rw [Gamma_ofReal, norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
    -- `(e^{Re ζ} cos)^{-a} = cos^{-a} e^{-a Re ζ}`
    have hpow : (1 / (Real.exp ζ.re * Real.cos (ζ.im + θ))) ^ a =
        Real.cos (ζ.im + θ) ^ (-a) * Real.exp (-(a * ζ.re)) := by
      rw [one_div, Real.inv_rpow hw.le, ← Real.rpow_neg hw.le,
        Real.mul_rpow (Real.exp_pos _).le hcos.le, ← Real.exp_mul, mul_neg, mul_comm ζ.re, mul_comm]
    simp only [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hw, hpow, norm_mul,
      hΓ, norm_exp, neg_re, re_ofReal_mul]
    ring

/-- **The bound of the remainder along a ray.** Under the hypotheses of
`TauCeti.norm_rayLaplace_cpow_div_one_add_sq_le`, the remainder of the expansion of the Laplace
integral of `t^{a - 1} / (1 + t²)` after `n` terms is at most `cos (Im ζ + θ)^{-a - 2 n} / sin δ`
times the first neglected term `Γ(a + 2 n) z^{-a - 2 n}`. -/
theorem norm_rayLaplace_cpow_div_one_add_sq_sub_sum_le {a : ℝ} (ha : 0 < a) {θ δ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ < π) (hθ : 2 * |θ| ≤ π - δ) {ζ : ℂ} (hζ : |ζ.im + θ| < π / 2) (n : ℕ) :
    ‖rayLaplace (fun t => t ^ ((a : ℂ) - 1) / (1 + t ^ 2)) θ ζ -
        ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma (a + 2 * m) * cexp (-((a + 2 * m) * ζ)))‖ ≤
      (Real.sin δ)⁻¹ * Real.cos (ζ.im + θ) ^ (-(a + 2 * n)) *
        ‖Gamma (a + 2 * n) * cexp (-((a + 2 * n) * ζ))‖ := by
  rw [rayLaplace_cpow_div_one_add_sq_eq_sum_add (by simpa using ha) (by linarith) hζ n,
    add_sub_cancel_left, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  simpa using norm_rayLaplace_cpow_div_one_add_sq_le (a := a + 2 * n) (by positivity) hδ₀ hδ hθ hζ

/-- The remainder bound on the ray `θ = -Im ζ`, where `z t` is positive, for `2 |Im ζ| ≤ π - δ`. -/
private theorem norm_rayLaplace_neg_im_sub_sum_le_inv_sin_mul {a : ℝ} (ha : 0 < a) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ < π) {ζ : ℂ} (hζ : 2 * |ζ.im| ≤ π - δ) (n : ℕ) :
    ‖rayLaplace (fun t => t ^ ((a : ℂ) - 1) / (1 + t ^ 2)) (-ζ.im) ζ -
        ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma (a + 2 * m) * cexp (-((a + 2 * m) * ζ)))‖ ≤
      (Real.sin δ)⁻¹ * ‖Gamma (a + 2 * n) * cexp (-((a + 2 * n) * ζ))‖ := by
  simpa only [add_neg_cancel, Real.cos_zero, Real.one_rpow, mul_one] using
    norm_rayLaplace_cpow_div_one_add_sq_sub_sum_le ha hδ₀ hδ (θ := -ζ.im) (ζ := ζ)
      (by rwa [abs_neg]) (by simp [Real.pi_pos]) n

/-- **The remainder on the ray `θ = -arg z` for `|arg z| ≤ π / 4`.** With `z = e^ζ` and
`|Im ζ| ≤ π / 4`, the remainder of the expansion of the Laplace integral of `t^{a - 1} / (1 + t²)`
after `n` terms is at most the first neglected term in modulus. -/
theorem norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le {a : ℝ} (ha : 0 < a) {ζ : ℂ}
    (hζ : |ζ.im| ≤ π / 4) (n : ℕ) :
    ‖rayLaplace (fun t => t ^ ((a : ℂ) - 1) / (1 + t ^ 2)) (-ζ.im) ζ -
        ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma (a + 2 * m) * cexp (-((a + 2 * m) * ζ)))‖ ≤
      ‖Gamma (a + 2 * n) * cexp (-((a + 2 * n) * ζ))‖ := by
  simpa only [Real.sin_pi_div_two, inv_one, one_mul] using
    norm_rayLaplace_neg_im_sub_sum_le_inv_sin_mul ha (δ := π / 2) (by positivity)
      (half_lt_self Real.pi_pos) (by linarith) n

/-- **The remainder on the ray `θ = -arg z` for `0 < |arg z| < π / 2`.** With `z = e^ζ` and
`0 < |Im ζ| < π / 2`, the remainder of the expansion of the Laplace integral of
`t^{a - 1} / (1 + t²)` after `n` terms is at most `1 / |sin (2 Im ζ)|` times the first neglected
term in modulus. For `|Im ζ| ≤ π / 4` the bound
`TauCeti.norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le` is better. -/
theorem norm_rayLaplace_neg_im_cpow_div_one_add_sq_sub_sum_le_div_abs_sin {a : ℝ} (ha : 0 < a)
    {ζ : ℂ} (hζ₀ : ζ.im ≠ 0) (hζ : |ζ.im| < π / 2) (n : ℕ) :
    ‖rayLaplace (fun t => t ^ ((a : ℂ) - 1) / (1 + t ^ 2)) (-ζ.im) ζ -
        ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma (a + 2 * m) * cexp (-((a + 2 * m) * ζ)))‖ ≤
      ‖Gamma (a + 2 * n) * cexp (-((a + 2 * n) * ζ))‖ / |Real.sin (2 * ζ.im)| := by
  have hpos := abs_pos.2 hζ₀
  have habs : |2 * ζ.im| = 2 * |ζ.im| := by rw [abs_mul, abs_two]
  have hsin : Real.sin (π - 2 * |ζ.im|) = |Real.sin (2 * ζ.im)| := by
    rw [Real.sin_pi_sub, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith), habs]
  simpa only [hsin, inv_mul_eq_div] using
    norm_rayLaplace_neg_im_sub_sum_le_inv_sin_mul ha (δ := π - 2 * |ζ.im|) (by linarith)
      (by linarith) (by linarith) n

/-- **The remainder on the ray `θ = -arg z / 2`, uniformly in a sector.** With `z = e^ζ` and
`|Im ζ| ≤ π - δ`, the remainder of the expansion of the Laplace integral of `t^{a - 1} / (1 + t²)`
after `n` terms is at most `sin (δ / 2)^{-a - 2 n} / sin δ` times the first neglected term in
modulus. -/
theorem norm_rayLaplace_neg_im_div_two_cpow_div_one_add_sq_sub_sum_le {a : ℝ} (ha : 0 < a) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ < π) {ζ : ℂ} (hζ : |ζ.im| ≤ π - δ) (n : ℕ) :
    ‖rayLaplace (fun t => t ^ ((a : ℂ) - 1) / (1 + t ^ 2)) (-(ζ.im / 2)) ζ -
        ∑ m ∈ Finset.range n, (-1) ^ m * (Gamma (a + 2 * m) * cexp (-((a + 2 * m) * ζ)))‖ ≤
      (Real.sin δ)⁻¹ * Real.sin (δ / 2) ^ (-(a + 2 * n)) *
        ‖Gamma (a + 2 * n) * cexp (-((a + 2 * n) * ζ))‖ := by
  have habs : |ζ.im / 2| = |ζ.im| / 2 := by rw [abs_div, abs_two]
  have hadd : ζ.im + -(ζ.im / 2) = ζ.im / 2 := by ring
  have hcos : Real.sin (δ / 2) ≤ Real.cos (ζ.im / 2) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (ζ.im / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by linarith)
  have hb := norm_rayLaplace_cpow_div_one_add_sq_sub_sum_le ha hδ₀ hδ (θ := -(ζ.im / 2)) (ζ := ζ)
    (by rw [abs_neg]; linarith) (by rw [hadd]; linarith) n
  rw [hadd] at hb
  refine hb.trans ?_
  gcongr ?_ * ?_ * _
  · exact (inv_pos.2 (Real.sin_pos_of_pos_of_lt_pi hδ₀ hδ)).le
  · exact Real.rpow_le_rpow_of_nonpos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      hcos (neg_nonpos.2 (by positivity))

/-- The terms of `TauCeti.rayLaplace_cpow_div_one_add_sq_eq_sum_add` at an integer exponent: for
`z ≠ 0`, `Γ(k + 1) e^{-(k + 1) log z} = k! / z^{k + 1}`. -/
theorem Gamma_natCast_add_one_mul_cexp_neg_mul_log {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    Gamma (k + 1) * cexp (-((k + 1) * log z)) = k.factorial / z ^ (k + 1) := by
  rw [Gamma_nat_eq_factorial, exp_neg, ← Nat.cast_succ, exp_natCast_mul, exp_log hz, div_eq_mul_inv]

/-! ## The positive real ray and the closed right half-plane -/

/-- `t ↦ e^{−zt}/(t² + 1)` is integrable on `(0, ∞)` for `Re z ≥ 0`. -/
theorem integrableOn_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) := by
  have hq : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ 2 + 1)⁻¹) (Ioi 0) := by
    simpa [add_comm] using (integrable_inv_one_add_sq.ofReal (𝕜 := ℂ)).integrableOn (s := Ioi 0)
  simpa only [smul_eq_mul, neg_mul, div_eq_mul_inv] using
    integrableOn_cexp_neg_mul_smul (q := fun t ↦ (((t : ℂ) ^ 2 + 1)⁻¹ : ℂ)) (by simpa using hq) hz

/-- `t ↦ t e^{−zt}/(t² + 1)` is integrable on `(0, ∞)` for `Re z > 0`. -/
theorem integrableOn_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ t * cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) := by
  have h := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  simpa only [IntegrableOn, div_mul_eq_mul_div, neg_mul, add_comm (1 : ℂ)] using
    integrable_div_one_add_sq_mul h.integrable

/-- Split the Laplace transform of `1/(t − i)` into the transforms of
`t/(t² + 1)` and `1/(t² + 1)` on the open right half-plane. -/
theorem integral_exp_neg_mul_smul_inv_sub_I_eq {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), cexp (-z * t) • ((t : ℂ) - I)⁻¹) =
      (∫ t in Ioi (0 : ℝ), t * cexp (-(z * t)) / (t ^ 2 + 1)) +
      I * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / (t ^ 2 + 1) := by
  rw [← integral_const_mul,
    ← integral_add (integrableOn_mul_exp_neg_mul_div_sq_add_one hz)
      ((integrableOn_exp_neg_mul_div_sq_add_one hz.le).const_mul I)]
  congr 1 with t
  have h1 := Complex.ofReal_sub_ne_zero_of_im_ne_zero (z := I) (by simp) t
  have h2 : (t : ℂ) ^ 2 + 1 ≠ 0 := (add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)
  rw [smul_eq_mul, neg_mul]
  field_simp
  linear_combination I_sq

/-- The derivative `(1 − t²)/(t² + 1)²` of `t/(t² + 1)` is integrable on the real line,
since its norm is bounded by `1/(1 + t²)`. -/
theorem integrable_one_sub_sq_div_sq_add_one_sq :
    Integrable fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) ^ 2 := by
  refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable
    (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      pow_ne_zero 2 ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)))) ?_
  refine .of_forall fun t ↦ ?_
  have hnum : ‖(1 : ℂ) - t ^ 2‖ ≤ 1 + t ^ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_one, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  rw [norm_div, norm_pow, norm_ofReal_sq_add_one]
  calc
    _ ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 := by gcongr
    _ = (1 + t ^ 2)⁻¹ := by field_simp

/-- One integration by parts:
`∫₀ᵀ t e^{−zt}/(t² + 1) dt → z⁻¹ ∫₀^∞ e^{−zt} (1 − t²)/(t² + 1)² dt` for `Re z ≥ 0`, `z ≠ 0`. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (z⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))) := by
  let f : ℝ → ℂ := fun t ↦ t / ((t : ℂ) ^ 2 + 1)
  let g : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) ^ 2
  have hg : Integrable g := integrable_one_sub_sq_div_sq_add_one_sq
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h := ((hasDerivAt_id' (t : ℂ)).fun_div ((hasDerivAt_pow 2 (t : ℂ)).add_const 1)
      ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t))).comp_ofReal
    refine h.congr_deriv ?_
    dsimp [g]
    ring
  have hfg (t : ℝ) (_ : 0 ≤ t) : f t = f 0 + ∫ u in (0 : ℝ)..t, g u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      hg.intervalIntegrable, add_sub_cancel]
  have hf : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with t ht
    dsimp [f]
    rw [norm_div, norm_real, Real.norm_of_nonneg ht.le, norm_ofReal_sq_add_one,
      div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ ht]
    nlinarith
  have hmul (t : ℝ) : cexp (-(z * t)) * f t = t * cexp (-(z * t)) / (t ^ 2 + 1) := by
    dsimp [f]
    rw [mul_comm, div_mul_eq_mul_div]
  simpa only [smul_eq_mul, neg_mul, hmul, show f 0 = 0 by simp [f], zero_add, g] using
    tendsto_intervalIntegral_cexp_neg_mul_smul_of_tendsto_zero hz hz0 hfg hg.integrableOn hf

/-! ## Integer powers on the positive real axis -/

/-- The one-term expansion of `∫₀^∞ e^{−xt} tⁿ/(t² + 1) dt` for `x > 0`: it differs from
`n!/x^{n+1}` by at most `(n + 2)!/x^{n+3}`. -/
theorem norm_integral_cexp_neg_mul_smul_pow_mul_inv_sq_add_one_sub_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖(∫ t in Ioi (0 : ℝ), cexp (-x * t) • ((t : ℂ) ^ n * ((t : ℂ) ^ 2 + 1)⁻¹)) -
      n.factorial / (x : ℂ) ^ (n + 1)‖ ≤ (n + 2).factorial / x ^ (n + 3) := by
  have hexp : cexp (Real.log x : ℂ) = x := by rw [← ofReal_exp, Real.exp_log hx]
  have hpow (m : ℕ) : cexp (-((m + 1 : ℂ) * Real.log x)) = ((x : ℂ) ^ (m + 1))⁻¹ := by
    rw [Complex.exp_neg, ← Nat.cast_add_one, Complex.exp_natCast_mul, hexp]
  have hray (m : ℕ) : rayLaplace (fun t ↦ t ^ ((m + 1 : ℂ) - 1) / (1 + t ^ 2)) 0 (Real.log x) =
      ∫ t in Ioi (0 : ℝ), cexp (-x * t) • ((t : ℂ) ^ m * ((t : ℂ) ^ 2 + 1)⁻¹) := by
    simp only [rayLaplace_zero_angle, hexp, add_sub_cancel_right, Complex.cpow_natCast, neg_mul,
      div_eq_mul_inv, add_comm (1 : ℂ)]
  have hsum := rayLaplace_cpow_div_one_add_sq_eq_sum_add (a := n + 1) (θ := 0) (ζ := Real.log x)
    (by simpa using n.cast_add_one_pos) (by simp [Real.pi_pos]) (by simp [Real.pi_pos]) 1
  have hbound := norm_rayLaplace_cpow_div_one_add_sq_le (a := (n + 2 : ℕ) + 1) (θ := 0)
    (δ := π / 2) (ζ := Real.log x) (by positivity) (by positivity) (by linarith [Real.pi_pos])
    (by rw [abs_zero]; linarith [Real.pi_pos]) (by simp [Real.pi_pos])
  rw [hray, Finset.sum_range_one, Nat.cast_zero, mul_zero, add_zero, Complex.Gamma_nat_eq_factorial,
    hpow, Nat.cast_one, mul_one, show (n + 1 + 2 : ℂ) - 1 = ((n + 2 : ℕ) + 1 : ℂ) - 1 by
      push_cast; ring] at hsum
  simp only [ofReal_add, ofReal_natCast, ofReal_one, Complex.Gamma_nat_eq_factorial, hpow,
    ofReal_im, add_zero, Real.sin_pi_div_two, Real.cos_zero, Real.one_rpow, inv_one, one_mul,
    norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hx.le] at hbound
  rw [hsum, pow_zero, one_mul, ← div_eq_mul_inv, add_sub_cancel_left, pow_one, neg_one_mul,
    norm_neg]
  exact hbound.trans_eq (div_eq_mul_inv _ _).symm

/-- `x^{n+1} ∫₀^∞ e^{−xt} tⁿ/(t² + 1) dt → n!` as `x → +∞`. -/
theorem tendsto_pow_mul_integral_cexp_neg_mul_smul_pow_mul_inv_sq_add_one_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (n + 1) *
      ∫ t in Ioi (0 : ℝ), cexp (-x * t) • ((t : ℂ) ^ n * ((t : ℂ) ^ 2 + 1)⁻¹)) atTop
      (𝓝 n.factorial) := by
  have hlim : Tendsto (fun x : ℝ ↦ (n + 2).factorial / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with x hx
  set J := ∫ t in Ioi (0 : ℝ), cexp (-x * t) • ((t : ℂ) ^ n * ((t : ℂ) ^ 2 + 1)⁻¹)
  rw [norm_norm, show (x : ℂ) ^ (n + 1) * J - n.factorial =
      (x : ℂ) ^ (n + 1) * (J - n.factorial / (x : ℂ) ^ (n + 1)) by field_simp, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hx.le]
  calc x ^ (n + 1) * ‖J - n.factorial / (x : ℂ) ^ (n + 1)‖
      ≤ x ^ (n + 1) * ((n + 2).factorial / x ^ (n + 3)) := by
        gcongr
        exact norm_integral_cexp_neg_mul_smul_pow_mul_inv_sq_add_one_sub_le n hx
    _ = (n + 2).factorial / x ^ 2 := by
        field_simp
        ring

end TauCeti
