/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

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

* `Complex.integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq`: the integral converges.
* `Complex.rayLaplace_cpow_div_one_add_sq_eq_sum_add`: the expansion with its exact remainder.
* `Complex.norm_rayLaplace_cpow_div_one_add_sq_le`: the bound along a ray.

## References

* *NIST Digital Library of Mathematical Functions*, 6.12(ii) and 7.12(ii), where this expansion and
  these bounds appear for `a = 1, 2` and `a = 1/2, 3/2`, <https://dlmf.nist.gov/6.12.ii>,
  <https://dlmf.nist.gov/7.12.ii>.
-/

public section

open MeasureTheory Set
open TauCeti (rayLaplace)
open scoped Real

namespace Complex

/-- On the ray `arg t = θ` with `2 |θ| ≤ π - δ` and `0 ≤ δ`, the denominator `1 + t²` has modulus at
least `sin δ`. -/
private theorem sin_le_norm_one_add_sq {θ δ : ℝ} (hδ : 0 ≤ δ) (hθ : 2 * |θ| ≤ π - δ)
    (r : ℝ) : Real.sin δ ≤ ‖1 + (r * cexp (θ * I)) ^ 2‖ := by
  have hsq : ‖1 + (r * cexp (θ * I)) ^ 2‖ ^ 2 = 1 + (r ^ 2) ^ 2 + 2 * r ^ 2 * Real.cos (2 * θ) := by
    have h := sq_norm_ofReal_add_mul_exp 1 (r ^ 2) (2 * θ)
    have he : cexp ((2 * θ : ℝ) * I) = cexp (θ * I) ^ 2 := by
      rw [← exp_natCast_mul]
      push_cast
      ring_nf
    rw [he, ofReal_one, ofReal_pow, ← mul_pow] at h
    rw [h]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hsq]
  -- `cos 2θ ≥ -cos δ`, and `1 - 2 r² cos δ + r⁴ ≥ sin² δ`
  have hcos : -Real.cos δ ≤ Real.cos (2 * θ) := by
    rw [← Real.cos_pi_sub, ← Real.cos_abs (2 * θ), abs_mul, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hθ
  nlinarith [Real.sin_sq_add_cos_sq δ, sq_nonneg (r ^ 2 - Real.cos δ),
    mul_le_mul_of_nonneg_left hcos (sq_nonneg r)]

/-- On a ray `|θ| < π / 2` the denominator `1 + t²` stays away from `0`. -/
private theorem exists_pos_le_norm_one_add_sq {θ : ℝ} (hθ : |θ| < π / 2) :
    ∃ c > 0, ∀ r : ℝ, c ≤ ‖1 + (r * cexp (θ * I)) ^ 2‖ := by
  have hδ : 0 < min (π - 2 * |θ|) (π / 2) := lt_min (by linarith) (by positivity)
  have h₁ := min_le_left (π - 2 * |θ|) (π / 2)
  have h₂ := min_le_right (π - 2 * |θ|) (π / 2)
  exact ⟨_, Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos]),
    sin_le_norm_one_add_sq hδ.le (by linarith)⟩

/-- For `Re a > 0` and `Re w > 0`, the integrand `e^{-w r} t^{a - 1}`, `t = r e^{iθ}`, is absolutely
integrable. -/
private theorem integrableOn_cexp_neg_mul_smul_ray_cpow {a : ℂ} (ha : 0 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 2) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ => cexp (-(w * r)) • (r * cexp (θ * I)) ^ (a - 1)) (Ioi 0) := by
  simpa using integrableOn_cexp_neg_mul_smul_ray_cpow_mul_one_add_cpow ha 0
    (hθ.trans (half_lt_self Real.pi_pos)) hw

/-- **Convergence along a ray.** For `Re a > 0`, `|θ| < π / 2` and `Re w > 0`, the integrand
`e^{-w r} q (r e^{iθ})` of `TauCeti.rayLaplace`, with `q (t) = t^{a - 1} / (1 + t²)`, is absolutely
integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq {a : ℂ} (ha : 0 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 2) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ => cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) / (1 + (r * cexp (θ * I)) ^ 2))) (Ioi 0) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_le_norm_one_add_sq hθ
  refine ((integrableOn_cexp_neg_mul_smul_ray_cpow ha hθ hw).norm.const_mul c⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun r => ?_)
  rw [norm_smul, norm_div, norm_smul, div_eq_inv_mul, mul_left_comm]
  gcongr
  exact hbound r

/-- One step of the expansion: `1 / (1 + t²) = 1 - t² / (1 + t²)`. -/
private theorem rayLaplace_cpow_div_one_add_sq_eq_sub {a : ℂ} (ha : 0 < a.re) {θ : ℝ}
    (hθ : |θ| < π / 2) {ζ : ℂ} (hζ : |ζ.im + θ| < π / 2) :
    rayLaplace (fun t => t ^ (a - 1) / (1 + t ^ 2)) θ ζ =
      Gamma a * cexp (-(a * ζ)) -
        rayLaplace (fun t => t ^ (a + 2 - 1) / (1 + t ^ 2)) θ ζ := by
  have hw : 0 < (cexp (ζ + θ * I)).re := re_exp_pos_of_abs_im_lt (by simpa using hζ)
  have hθ' : θ ∈ Ioc (-π) π := by
    constructor <;> linarith [(abs_lt.1 hθ).1, (abs_lt.1 hθ).2, Real.pi_pos]
  rw [← TauCeti.rayLaplace_cpow_sub_one ha hθ' hζ,
    ← TauCeti.rayLaplace_sub (integrableOn_cexp_neg_mul_smul_ray_cpow ha hθ hw)
      (integrableOn_cexp_neg_mul_smul_ray_cpow_div_one_add_sq
        (by rw [add_re, re_ofNat]; positivity) hθ hw)]
  refine TauCeti.rayLaplace_congr (fun r hr => ?_) ζ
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
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hw
  have hintegrable : IntegrableOn (fun r : ℝ => (Real.sin δ)⁻¹ * (r ^ (a - 1) *
      Real.exp (-(Real.exp ζ.re * Real.cos (ζ.im + θ) * r)))) (Ioi 0) := by
    refine (Integrable.of_integral_ne_zero ?_).const_mul _
    rw [hint]
    have := Real.Gamma_pos_of_pos ha
    positivity
  rw [TauCeti.rayLaplace_def, norm_smul, norm_exp_ofReal_mul_I, one_mul]
  refine (norm_integral_le_of_norm_le hintegrable ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hpow : ‖((r : ℂ) * cexp (θ * I)) ^ ((a : ℂ) - 1)‖ = r ^ (a - 1) := by
      rw [← ofReal_one, ← ofReal_sub, norm_cpow_real, norm_ofReal_mul_exp_mul_I hr.le]
    rw [norm_smul, norm_div, hpow, norm_exp, neg_re, re_mul_ofReal, hre, div_eq_inv_mul,
      mul_left_comm, mul_comm (Real.exp _) (r ^ _)]
    gcongr
    exact sin_le_norm_one_add_sq hδ₀.le hθ r
  · have hΓ : ‖Gamma (a : ℂ)‖ = Real.Gamma a := by
      rw [Gamma_ofReal, norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
    rw [integral_const_mul, hint, norm_mul, hΓ, norm_exp, neg_re, re_ofReal_mul, one_div,
      Real.inv_rpow hw.le, ← Real.rpow_neg hw.le, Real.mul_rpow (Real.exp_pos _).le hcos.le,
      ← Real.exp_mul]
    ring_nf

end Complex
