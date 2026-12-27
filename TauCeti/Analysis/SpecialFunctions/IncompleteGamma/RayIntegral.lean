/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The upper incomplete Gamma function as a Laplace integral along a ray

For `Re z > 0`, `Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−zt} (1 + t)^{a−1} dt` (DLMF 8.6.5). The kernel
`(1 + t)^{a−1}` is holomorphic off the ray `(−∞, −1]`, so the path of integration can be rotated to
any ray `arg t = θ` with `|θ| < π`; the rotated integral converges for `|ph z + θ| < π/2`. As `θ`
varies these sectors cover `|ph z| < 3π/2`, which is wider than the principal sheet. In the
logarithmic coordinate `w` of `z = e^w` the rotated integrals represent the continuation
`Complex.upperIncompleteGammaLog` on the whole strip `|Im w| < 3π/2`.

The integral also bounds the continuation. For `Re a ≤ 1` the kernel is bounded on each ray, and
`z^{1−a} e^z Γ(a, z)` is bounded by a constant depending only on `a`, `θ` and `ph z + θ`.

## Main results

* `Complex.upperIncompleteGammaLog_eq_exp_mul_rayLaplace`: for `|θ| < π` and `|Im w + θ| < π/2`,
  `Γ(a, e^w) = e^{aw − e^w} ∫₀^{∞ e^{iθ}} e^{−e^w t} (1 + t)^{a−1} dt`;
* `Complex.upperIncompleteGamma_eq_cpow_mul_exp_neg_mul_integral`: DLMF 8.6.5, for `Re z > 0`;
* `Complex.norm_exp_mul_upperIncompleteGammaLog_le`: for `Re a ≤ 1`,
  `|e^{(1−a)w + e^w} Γ(a, e^w)| ≤ e^{π |Im a|} cos(θ/2)^{Re a − 1} / cos(Im w + θ)`.

## References

* NIST Digital Library of Mathematical Functions, 8.6.5, <https://dlmf.nist.gov/8.6.E5>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 4, §§2.1–2.4,
  pp. 109–111 (rotation of the path for `Γ(a, z)`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-- Along a ray `|θ| < π`, `r ↦ e^{−Wr} (1 + r e^{iθ})^d` is integrable on `(0, ∞)` for
`Re W > 0`. -/
private theorem integrableOn_exp_neg_mul_one_add_cpow_ray (d : ℂ) {θ : ℝ} (hθ : |θ| < π) {W : ℂ}
    (hW : 0 < W.re) :
    IntegrableOn (fun r : ℝ => cexp (-(W * r)) * (1 + r * cexp (θ * I)) ^ d) (Ioi 0) := by
  have hG := TauCeti.integrableOn_exp_neg_mul_mul_rpow_mul_one_add_rpow hW
    (by norm_num : (-1 : ℝ) < 0) (max 0 d.re)
  refine (hG.const_mul (Real.exp (π * |d.im|) * Real.cos (θ / 2) ^ min 0 d.re)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [norm_mul, norm_exp, neg_re, re_mul_ofReal, Real.rpow_zero, mul_one, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_one_add_ofReal_mul_exp_mul_I_cpow_le hθ hr.le d)
    (Real.exp_pos _).le

/-- On the half-plane `Re z ≥ 1`, `Γ(a, z) = O((1 + |z|)^m e^{−Re z})` with a natural exponent
`m` depending only on `a`. -/
private theorem exists_norm_upperIncompleteGamma_le (a : ℂ) : ∃ (C : ℝ) (m : ℕ), ∀ z : ℂ,
    1 ≤ z.re → ‖upperIncompleteGamma a z‖ ≤ C * ((1 + ‖z‖) ^ m * Real.exp (-z.re)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (a - 1).re
  have hG := TauCeti.integrableOn_exp_neg_mul_mul_rpow_mul_one_add_rpow one_pos
    (by norm_num : (-1 : ℝ) < 0) m
  refine ⟨Real.exp (π * |(a - 1).im|) *
    ∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * t ^ (0 : ℝ) * (1 + t) ^ (m : ℝ), m, fun z hz => ?_⟩
  rw [upperIncompleteGamma_def, norm_mul, norm_exp, neg_re]
  have hbound : ‖∫ t in Ioi (0 : ℝ), (z + t) ^ (a - 1) * cexp (-(t : ℂ))‖ ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (π * |(a - 1).im|) * (1 + ‖z‖) ^ m *
        (Real.exp (-(1 * t)) * t ^ (0 : ℝ) * (1 + t) ^ (m : ℝ)) := by
    refine norm_integral_le_of_norm_le (hG.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hone : 1 ≤ ‖z + t‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [add_re, ofReal_re]
      linarith
    have hup : ‖z + t‖ ≤ (1 + ‖z‖) * (1 + t) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_of_nonneg ht.le]
      nlinarith [norm_nonneg z]
    have hpow : ‖z + t‖ ^ (a - 1).re ≤ (1 + ‖z‖) ^ m * (1 + t) ^ (m : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]
      refine (Real.rpow_le_rpow_of_exponent_le hone hm).trans ?_
      rw [Real.rpow_natCast]
      gcongr
    have hexp : ‖cexp (-(t : ℂ))‖ = Real.exp (-t) := by
      rw [← ofReal_neg, norm_exp_ofReal]
    rw [norm_mul, hexp, one_mul, Real.rpow_zero, mul_one]
    calc ‖(z + t) ^ (a - 1)‖ * Real.exp (-t)
        ≤ (1 + ‖z‖) ^ m * (1 + t) ^ (m : ℝ) * Real.exp (π * |(a - 1).im|) * Real.exp (-t) := by
          gcongr
          exact (norm_cpow_le_mul_exp _ _).trans (by gcongr)
      _ = _ := by ring
  rw [integral_const_mul] at hbound
  calc _ ≤ Real.exp (-z.re) * _ := mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = _ := by ring

/-- `Γ(a, z) → 0` along every ray `z = z₀ + r v` entering the right half-plane, `Re v > 0`. -/
private theorem tendsto_upperIncompleteGamma_add_ofReal_mul (a z₀ : ℂ) {v : ℂ} (hv : 0 < v.re) :
    Tendsto (fun r : ℝ => upperIncompleteGamma a (z₀ + r * v)) atTop (𝓝 0) := by
  obtain ⟨C, m, hC⟩ := exists_norm_upperIncompleteGamma_le a
  have hre (r : ℝ) : (z₀ + r * v).re = z₀.re + v.re * r := by
    rw [add_re, re_ofReal_mul, mul_comm]
  have hlim : Tendsto (fun r : ℝ => |C| * ((1 + ‖z₀‖ + ‖v‖) ^ m * Real.exp (-z₀.re)) *
      (r ^ m * Real.exp (-v.re * r))) atTop (𝓝 0) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop m hv).tendsto_div_nhds_zero
    simpa [neg_mul, Real.exp_neg, div_eq_mul_inv] using
      h.const_mul (|C| * ((1 + ‖z₀‖ + ‖v‖) ^ m * Real.exp (-z₀.re)))
  refine squeeze_zero_norm' ?_ hlim
  have hlarge : ∀ᶠ r : ℝ in atTop, 1 ≤ (z₀ + r * v).re := by
    simp_rw [hre]
    exact (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hv)).eventually_ge_atTop 1
  filter_upwards [hlarge, eventually_ge_atTop 1] with r hr hr1
  have hnorm : 1 + ‖z₀ + r * v‖ ≤ (1 + ‖z₀‖ + ‖v‖) * r := by
    have h := norm_add_le z₀ (r * v)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)] at h
    nlinarith [norm_nonneg z₀]
  calc ‖upperIncompleteGamma a (z₀ + r * v)‖
      ≤ C * ((1 + ‖z₀ + r * v‖) ^ m * Real.exp (-(z₀ + r * v).re)) := hC _ hr
    _ ≤ |C| * (((1 + ‖z₀‖ + ‖v‖) * r) ^ m * Real.exp (-(z₀ + r * v).re)) := by
        gcongr
        exact le_abs_self C
    _ = _ := by rw [hre, mul_pow, neg_add, Real.exp_add, neg_mul]; ring

/-- `1 + r e^{iθ}` has argument tending to `θ` as `r → ∞`, for `|θ| < π`. -/
private theorem tendsto_arg_one_add_ofReal_mul_exp {θ : ℝ} (hθ : |θ| < π) :
    Tendsto (fun r : ℝ => arg (1 + r * cexp (θ * I))) atTop (𝓝 θ) := by
  have hmem : cexp (θ * I) ∈ slitPlane := exp_mem_slitPlane_of_abs_im_lt (by simpa using hθ)
  have harg : arg (cexp (θ * I)) = θ := by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hθ
    rw [arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨h₁, by linarith⟩
  have hlim : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) + cexp (θ * I)) atTop (𝓝 (cexp (θ * I))) := by
    simpa using ((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).add_const
      (cexp (θ * I))
  rw [← harg]
  refine tendsto_arg_of_tendsto_ofReal_mul (c := fun r : ℝ => r⁻¹) hmem
    ((eventually_gt_atTop 0).mono fun r hr => inv_pos.2 hr) ?_
  rw [harg]
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  rw [mul_add, mul_one, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hr, ofReal_one, one_mul]

/-- Along the ray `|θ| < π`, the continuation `Γ(a, e^{w + log(1 + r e^{iθ})})` tends to `0` as
`r → ∞`, when the ray points into the right half-plane at `e^w`. -/
private theorem tendsto_upperIncompleteGammaLog_add_log (a : ℂ) {w : ℂ} {θ : ℝ} (hθ : |θ| < π)
    (hw : |w.im + θ| < π / 2) :
    Tendsto (fun r : ℝ => upperIncompleteGammaLog a (w + log (1 + r * cexp (θ * I)))) atTop
      (𝓝 0) := by
  have hv : 0 < (cexp (w + θ * I)).re := by
    rw [exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 (by simpa using hw)))
  refine (tendsto_upperIncompleteGamma_add_ofReal_mul a (cexp w) hv).congr' ?_
  have him : ∀ᶠ r : ℝ in atTop, |w.im + arg (1 + r * cexp (θ * I))| < π / 2 :=
    (((tendsto_arg_one_add_ofReal_mul_exp hθ).const_add w.im).abs).eventually_lt_const hw
  filter_upwards [him, eventually_ge_atTop 0] with r hr hr0
  rw [upperIncompleteGammaLog_eq_upperIncompleteGamma_exp a, exp_add w (log _),
    exp_log (slitPlane_ne_zero (one_add_ofReal_mul_exp_mul_I_mem_slitPlane hθ hr0)), exp_add]
  · congr 1
    ring
  · rw [add_im, log_im]
    linarith [Real.pi_pos]

/-- **DLMF 8.6.5 along a rotated ray.** For `|θ| < π` and `|Im w + θ| < π/2`,
`Γ(a, e^w) = e^{aw − e^w} ∫₀^{∞ e^{iθ}} e^{−e^w t} (1 + t)^{a−1} dt`, where the left side is the
continuation of `Γ(a, z)` to the logarithmic plane. As `θ` varies, this covers the strip
`|Im w| < 3π/2`. -/
theorem upperIncompleteGammaLog_eq_exp_mul_rayLaplace (a : ℂ) {w : ℂ} {θ : ℝ} (hθ : |θ| < π)
    (hw : |w.im + θ| < π / 2) :
    upperIncompleteGammaLog a w =
      cexp (a * w - cexp w) * TauCeti.rayLaplace (fun t => (1 + t) ^ (a - 1)) θ w := by
  have hW : 0 < (cexp (w + θ * I)).re := by
    rw [exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 (by simpa using hw)))
  -- the path `t = r e^{iθ}`, followed in the logarithmic plane by `u = w + log (1 + t)`
  have hderiv (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun r : ℝ => upperIncompleteGammaLog a (w + log (1 + r * cexp (θ * I))))
        (-(cexp (a * w - cexp w) * cexp (θ * I)) *
          (cexp (-(cexp (w + θ * I) * r)) * (1 + r * cexp (θ * I)) ^ (a - 1))) r := by
    have hmem := one_add_ofReal_mul_exp_mul_I_mem_slitPlane hθ hr
    have hp : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * cexp (θ * I)) (cexp (θ * I)) r := by
      simpa using ((hasDerivAt_id (r : ℂ)).comp_ofReal.mul_const (cexp (θ * I))).const_add 1
    have h := (hasDerivAt_upperIncompleteGammaLog a (w + log (1 + r * cexp (θ * I)))).comp_of_eq r
      ((hp.clog_real hmem).const_add w) rfl
    refine h.congr_deriv ?_
    have hne := slitPlane_ne_zero hmem
    set p : ℂ := 1 + r * cexp (θ * I) with hpdef
    have hexp : cexp (a * (w + log p) - cexp (w + log p)) =
        cexp (a * w - cexp w) * cexp (-(cexp (w + θ * I) * r)) * (p ^ (a - 1) * p) := by
      rw [cpow_sub _ _ hne, cpow_one, div_mul_cancel₀ _ hne, cpow_def_of_ne_zero hne, ← exp_add,
        ← exp_add, exp_add w (log p), exp_log hne, exp_add w, hpdef]
      congr 1
      ring
    rw [hexp]
    field_simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_exp_neg_mul_one_add_cpow_ray (a - 1) hθ hW).const_mul _)
    (tendsto_upperIncompleteGammaLog_add_log a hθ hw)
  rw [integral_const_mul] at h
  simp only [ofReal_zero, zero_mul, add_zero, log_one, zero_sub] at h
  rw [TauCeti.rayLaplace_def]
  simp only [smul_eq_mul]
  linear_combination h

/-- **DLMF 8.6.5**: `Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−zt} (1 + t)^{a−1} dt` for `Re z > 0` and
every `a`. -/
theorem upperIncompleteGamma_eq_cpow_mul_exp_neg_mul_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z =
      z ^ a * cexp (-z) * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * (1 + t) ^ (a - 1) := by
  have hmem : z ∈ slitPlane := Or.inl hz
  have hz0 := slitPlane_ne_zero hmem
  have h := upperIncompleteGammaLog_eq_exp_mul_rayLaplace a (w := log z) (θ := 0)
    (by simpa using Real.pi_pos)
    (by simpa [log_im] using abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [upperIncompleteGammaLog_log hmem, TauCeti.rayLaplace_zero_angle, exp_log hz0] at h
  rw [h, cpow_def_of_ne_zero hz0, ← exp_add]
  simp only [smul_eq_mul]
  ring_nf

/-- **The bound along a ray.** For `Re a ≤ 1`, `|θ| < π` and `|Im w + θ| < π/2`,
`|e^{(1−a)w + e^w} Γ(a, e^w)| ≤ e^{π |Im a|} cos(θ/2)^{Re a − 1} / cos(Im w + θ)`. The bound
depends on `w` only through `Im w`, so it is uniform in `|z|` for `z = e^w`. -/
theorem norm_exp_mul_upperIncompleteGammaLog_le {a w : ℂ} (ha : a.re ≤ 1) {θ : ℝ} (hθ : |θ| < π)
    (hw : |w.im + θ| < π / 2) :
    ‖cexp ((1 - a) * w + cexp w) * upperIncompleteGammaLog a w‖ ≤
      Real.exp (π * |a.im|) * Real.cos (θ / 2) ^ (a.re - 1) / Real.cos (w.im + θ) := by
  have hcos : 0 < Real.cos (w.im + θ) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hw)
  have hWre : (cexp (w + θ * I)).re = Real.exp w.re * Real.cos (w.im + θ) := by simp [exp_re]
  have hW : 0 < (cexp (w + θ * I)).re := hWre ▸ mul_pos (Real.exp_pos _) hcos
  set K : ℝ := Real.exp (π * |a.im|) * Real.cos (θ / 2) ^ (a.re - 1)
  have hint : ‖∫ r in Ioi (0 : ℝ),
      cexp (-(cexp (w + θ * I) * r)) • (1 + r * cexp (θ * I)) ^ (a - 1)‖ ≤
        K * (cexp (w + θ * I)).re⁻¹ := by
    have hval : ∫ r in Ioi (0 : ℝ), K * Real.exp (-(cexp (w + θ * I)).re * r) =
        K * (cexp (w + θ * I)).re⁻¹ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
      simp [div_neg, neg_div]
    rw [← hval]
    refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hW).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have h := norm_one_add_ofReal_mul_exp_mul_I_cpow_le hθ hr.le (a - 1)
    rw [sub_re, one_re, sub_im, one_im, sub_zero, min_eq_right (by linarith),
      max_eq_left (by linarith), Real.rpow_zero, mul_one] at h
    rw [norm_smul, norm_exp, neg_re, re_mul_ofReal, neg_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hsplit : cexp ((1 - a) * w + cexp w) * cexp (a * w - cexp w) = cexp w := by
    rw [← exp_add]
    ring_nf
  rw [upperIncompleteGammaLog_eq_exp_mul_rayLaplace a hθ hw, ← mul_assoc, hsplit,
    TauCeti.rayLaplace_def, norm_mul, norm_smul, norm_exp_ofReal_mul_I, one_mul, norm_exp]
  refine (mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le).trans_eq ?_
  rw [hWre]
  field_simp

end Complex
