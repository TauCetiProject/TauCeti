/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Exp.Complex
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
* `TauCeti.norm_rayLaplace_cpow_div_one_add_sq_le`: the bound along a ray.

On the positive real ray, the weight `1/(t² + 1)` gives absolute convergence for `Re z ≥ 0`.
For `t/(t² + 1)`, integration by parts gives convergence even on the imaginary axis away
from zero (`TauCeti.tendsto_integral_mul_exp_neg_mul_div_sq_add_one`).
`TauCeti.re_integral_weighted_exp_pos` gives positivity for positive real weights.

## References

* *NIST Digital Library of Mathematical Functions*, 6.12(ii) and 7.12(ii), where this expansion and
  these bounds appear for `a = 1, 2` and `a = 1/2, 3/2`, <https://dlmf.nist.gov/6.12.ii>,
  <https://dlmf.nist.gov/7.12.ii>.
-/

public section

open Complex MeasureTheory Set
open scoped Real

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

/-! ## The positive real ray and the closed right half-plane -/

open Filter
open scoped Topology

/-- The Laplace kernel with weight `1/(t² + 1)` is dominated by that weight for `Re z ≥ 0`. -/
theorem norm_exp_neg_mul_div_sq_add_one_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(z * t)) / (t ^ 2 + 1)‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [norm_div, norm_ofReal_sq_add_one, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity)
    (by simpa only [neg_mul] using Complex.norm_exp_neg_mul_ofReal_le_one hz ht)

/-- The Laplace kernel with weight `1/(t² + 1)` is continuous on the real line. -/
theorem continuous_exp_neg_mul_div_sq_add_one (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1) :=
  Continuous.div (by fun_prop) (by fun_prop)
    fun t ↦ (add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)

/-- `t ↦ e^{−zt}/(t² + 1)` is integrable on `(0, ∞)` for `Re z ≥ 0`. -/
theorem integrableOn_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono'
    (continuous_exp_neg_mul_div_sq_add_one z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      norm_exp_neg_mul_div_sq_add_one_le hz (le_of_lt ht))

/-- `t ↦ t e^{−zt}/(t² + 1)` is integrable on `(0, ∞)` for `Re z > 0`. -/
theorem integrableOn_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ t * cexp (-(z * t)) / (t ^ 2 + 1)) (Ioi 0) := by
  have h := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  simpa only [IntegrableOn, div_mul_eq_mul_div, neg_mul, add_comm (1 : ℂ)] using
    integrable_div_one_add_sq_mul h.integrable

/-- For real `x` and a weight `a` positive on `(0, ∞)`, the integral of
`a(t) exp(-xt) / (t² + 1)` over that half-line has positive real part whenever integrable. -/
theorem re_integral_weighted_exp_pos {x : ℝ} (a : ℝ → ℝ)
    (ha : ∀ t, 0 < t → 0 < a t)
    (hint : IntegrableOn (fun t : ℝ ↦ a t * cexp (-(x * t)) / (t ^ 2 + 1)) (Ioi 0)) :
    0 < (∫ t in Ioi (0 : ℝ), a t * cexp (-(x * t)) / (t ^ 2 + 1)).re := by
  rw [← reCLM_apply, ← reCLM.integral_comp_comm hint]
  refine setIntegral_pos_of_ae_pos (by simp) (reCLM.integrable_comp hint) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h : 0 < a t * Real.exp (-(x * t)) / (t ^ 2 + 1) :=
    div_pos (mul_pos (ha t ht) (Real.exp_pos _)) (by positivity)
  rw [← Complex.ofReal_re (a t * Real.exp (-(x * t)) / (t ^ 2 + 1))] at h
  push_cast at h
  exact h

/-- The integrand left over when `∫ t e^{−zt}/(t² + 1) dt` is integrated by parts once. -/
theorem norm_exp_neg_mul_one_sub_sq_div_sq_add_one_sq_le {z : ℂ} (hz : 0 ≤ z.re)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)‖ ≤ (1 + t ^ 2)⁻¹ := by
  have hexp : ‖cexp (-(z * t))‖ ≤ 1 := by
    simpa only [neg_mul] using Complex.norm_exp_neg_mul_ofReal_le_one hz ht
  have hnum : ‖(1 : ℂ) - t ^ 2‖ ≤ 1 + t ^ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_one, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hrat : ‖((1 : ℂ) - t ^ 2) / (t ^ 2 + 1) ^ 2‖ ≤ (1 + t ^ 2)⁻¹ :=
    calc ‖((1 : ℂ) - t ^ 2) / (t ^ 2 + 1) ^ 2‖
        = ‖(1 : ℂ) - t ^ 2‖ / (1 + t ^ 2) ^ 2 := by
          rw [norm_div, norm_pow, norm_ofReal_sq_add_one]
      _ ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 := by gcongr
      _ = (1 + t ^ 2)⁻¹ := by field_simp
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans hrat

/-- Continuity of the kernel obtained by integrating by parts. -/
theorem continuous_exp_neg_mul_one_sub_sq_div_sq_add_one_sq (z : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2) :=
  Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun t ↦ pow_ne_zero 2 ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t)))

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

/-- The derivative of `t/(t² + 1)` weighted by `exp(-zt)` is integrable on the positive
half-line even when `Re z = 0`. -/
theorem integrableOn_exp_neg_mul_one_sub_sq_div_sq_add_one_sq {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono'
    (continuous_exp_neg_mul_one_sub_sq_div_sq_add_one_sq z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      norm_exp_neg_mul_one_sub_sq_div_sq_add_one_sq_le hz (le_of_lt ht))

/-- One integration by parts:
`∫₀ᵀ t e^{−zt}/(t² + 1) dt → z⁻¹ ∫₀^∞ e^{−zt} (1 − t²)/(t² + 1)² dt` for `Re z ≥ 0`, `z ≠ 0`. -/
theorem tendsto_integral_mul_exp_neg_mul_div_sq_add_one {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1)) atTop
      (𝓝 (z⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2))) := by
  have hint := integrableOn_exp_neg_mul_one_sub_sq_div_sq_add_one_sq hz
  have hparts (T : ℝ) (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, t * cexp (-(z * t)) / (t ^ 2 + 1) =
      z⁻¹ * (∫ t in (0 : ℝ)..T, cexp (-(z * t)) * ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2)) -
        z⁻¹ * (cexp (-(z * T)) / (T ^ 2 + 1) * T) := by
    let f : ℝ → ℂ := fun t ↦ t / ((t : ℂ) ^ 2 + 1)
    let g : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) ^ 2
    have hg : Continuous g := by
      simpa [g] using continuous_exp_neg_mul_one_sub_sq_div_sq_add_one_sq 0
    have hd (t : ℝ) : HasDerivAt f (g t) t := by
      have h := ((hasDerivAt_id' (t : ℂ)).fun_div ((hasDerivAt_pow 2 (t : ℂ)).add_const 1)
        ((add_comm _ _).trans_ne (one_add_ofReal_sq_ne_zero t))).comp_ofReal
      refine h.congr_deriv ?_
      dsimp [g]
      ring
    have h := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral (f := f) z hT
      (hg.intervalIntegrable 0 T) fun t _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
          (hg.intervalIntegrable 0 t), add_sub_cancel]
    have hmul (t : ℝ) : cexp (-(z * t)) * f t = t * cexp (-(z * t)) / (t ^ 2 + 1) := by
      dsimp [f]
      rw [mul_comm, div_mul_eq_mul_div]
    simp only [smul_eq_mul, hmul, show f 0 = 0 by simp [f], sub_zero, neg_mul, g] at h
    rw [← mul_sub, eq_inv_mul_iff_mul_eq₀ hz0, div_mul_eq_mul_div, mul_comm (cexp _) (↑T : ℂ)]
    linear_combination -h
  have hbdry : Tendsto (fun T : ℝ ↦ cexp (-(z * T)) / (T ^ 2 + 1) * T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_real, Real.norm_of_nonneg hT.le]
    refine (mul_le_mul_of_nonneg_right
      (norm_exp_neg_mul_div_sq_add_one_le hz hT.le) hT.le).trans ?_
    rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hT]
    nlinarith
  have hlim := ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul z⁻¹).sub
    (hbdry.const_mul z⁻¹)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT using (hparts T hT).symm

end TauCeti
