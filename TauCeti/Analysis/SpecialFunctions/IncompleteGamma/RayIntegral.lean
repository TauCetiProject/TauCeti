/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.KummerLaplace
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The upper incomplete Gamma function as a Laplace integral along a ray

For `Re z > 0`, `Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−zt} (1 + t)^{a−1} dt` (DLMF 8.6.5). The kernel
`(1 + t)^{a−1}` is holomorphic off the ray `(−∞, −1]`, so the path of integration can be rotated to
any ray `arg t = θ` with `|θ| < π`; the rotated integral converges for `|ph z + θ| < π/2`. As `θ`
varies these sectors cover `|ph z| < 3π/2`, which is wider than the principal sheet. In the
logarithmic coordinate `w` of `z = e^w` the rotated integrals represent the continuation
`Complex.upperIncompleteGammaLog` on the whole strip `|Im w| < 3π/2`: on the principal sheet this is
the ray independence of `Complex.kummerLaplace`, and both sides are holomorphic in `w`.

The integral also bounds the continuation. For `Re a ≤ 1` the kernel is bounded on each ray, and
`z^{1−a} e^z Γ(a, z)` is bounded by a constant depending only on `a`, `θ` and `ph z + θ`.

## Main results

* `Complex.upperIncompleteGammaLog_eq_exp_mul_rayLaplace`: for `|θ| < π` and `|Im w + θ| < π/2`,
  `Γ(a, e^w) = e^{aw − e^w} ∫₀^{∞ e^{iθ}} e^{−e^w t} (1 + t)^{a−1} dt`;
* `Complex.upperIncompleteGamma_eq_cpow_mul_exp_neg_mul_integral`: DLMF 8.6.5, for `Re z > 0`,
  the explicit form of `Complex.kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma`,
  which is 8.6.5 on the slit plane in terms of `Complex.kummerLaplace`;
* `Complex.norm_exp_mul_upperIncompleteGammaLog_le`: for `Re a ≤ 1`,
  `|e^{(1−a)w + e^w} Γ(a, e^w)| ≤ e^{π |Im a|} cos(θ/2)^{Re a − 1} / cos(Im w + θ)`;
* `Complex.norm_upperIncompleteGammaLog_le`: `|Γ(a, z)| ≤ |z^a e^{−z}| / (Re z − c)` for every `a`,
  when `Re z > c ≥ max (Re a − 1) 0`.

## References

* NIST Digital Library of Mathematical Functions, 8.6.5, <https://dlmf.nist.gov/8.6.E5>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 4, §§2.1–2.4,
  pp. 109–111 (rotation of the path for `Γ(a, z)`).

The proofs are new; nothing is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-- The rotated-ray formula on the principal sheet `|Im u| < π`, where it is the ray integral for
`Complex.kummerLaplace 0 (a - 1)`. -/
private theorem upperIncompleteGammaLog_eq_exp_mul_rayLaplace_of_abs_im_lt (a : ℂ) {u : ℂ} {θ : ℝ}
    (hθ : |θ| < π) (hu : |u.im| < π) (huθ : |u.im + θ| < π / 2) :
    upperIncompleteGammaLog a u =
      cexp (a * u - cexp u) * TauCeti.rayLaplace (fun t => (1 + t) ^ (a - 1)) θ u := by
  have hmem : cexp u ∈ slitPlane := exp_mem_slitPlane_of_abs_im_lt hu
  have harg : arg (cexp u) = u.im := by
    rw [arg_exp, toIocMod_eq_self]
    constructor <;> linarith [abs_lt.1 hu]
  have h := kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma a hmem
  rw [kummerLaplace_eq_ray_integral 0 (a - 1) hmem hθ (by rwa [harg])] at h
  have hpow : cexp u ^ (-a) = cexp (-(a * u)) := by
    rw [cpow_def_of_ne_zero (exp_ne_zero u), log_exp (abs_lt.1 hu).1 (abs_lt.1 hu).2.le]
    ring_nf
  have hcancel : cexp (a * u - cexp u) * (cexp (-(a * u)) * cexp (cexp u)) = 1 := by
    rw [← exp_add, ← exp_add, exp_eq_one_iff]
    exact ⟨0, by push_cast; ring⟩
  have hker (r : ℝ) : cexp (-(cexp (u + θ * I) * r)) =
      cexp (-cexp u * (r * cexp (θ * I))) := by
    rw [exp_add]
    ring_nf
  rw [hpow] at h
  simp only [pow_zero, mul_one] at h
  rw [upperIncompleteGammaLog_eq_upperIncompleteGamma_exp a hu, TauCeti.rayLaplace_def]
  simp only [hker, smul_eq_mul]
  rw [h, ← mul_assoc, hcancel, one_mul]

/-- **DLMF 8.6.5 along a rotated ray.** For `|θ| < π` and `|Im w + θ| < π/2`,
`Γ(a, e^w) = e^{aw − e^w} ∫₀^{∞ e^{iθ}} e^{−e^w t} (1 + t)^{a−1} dt`, where the left side is the
continuation of `Γ(a, z)` to the logarithmic plane. As `θ` varies, this covers the strip
`|Im w| < 3π/2`. -/
theorem upperIncompleteGammaLog_eq_exp_mul_rayLaplace (a : ℂ) {w : ℂ} {θ : ℝ} (hθ : |θ| < π)
    (hw : |w.im + θ| < π / 2) :
    upperIncompleteGammaLog a w =
      cexp (a * w - cexp w) * TauCeti.rayLaplace (fun t => (1 + t) ^ (a - 1)) θ w := by
  -- both sides are holomorphic on the strip `|Im u + θ| < π/2`
  have hdom : TauCeti.rayLaplaceDomain 0 θ = {u : ℂ | |u.im + θ| < π / 2} := by
    ext u
    rw [TauCeti.mem_rayLaplaceDomain, mem_ofPred_eq, and_iff_left_iff_imp, exp_re]
    exact fun hu => mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo (abs_lt.1 (by simpa using hu)))
  have hopen := TauCeti.isOpen_rayLaplaceDomain 0 θ
  have hconn : IsPreconnected (TauCeti.rayLaplaceDomain 0 θ) := by
    have h : {u : ℂ | |u.im + θ| < π / 2} = {u | -(π / 2) - θ < u.im} ∩ {u | u.im < π / 2 - θ} := by
      ext u
      simp only [mem_ofPred_eq, mem_inter_iff, abs_lt, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    rw [hdom, h]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hray : DifferentiableOn ℂ (TauCeti.rayLaplace (fun t => (1 + t) ^ (a - 1)) θ)
      (TauCeti.rayLaplaceDomain 0 θ) := by
    refine TauCeti.differentiableOn_rayLaplace fun W hW => ?_
    have hW' : W * cexp (-(θ * I)) * cexp (θ * I) = W := by
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    refine (integrableOn_exp_neg_mul_mul_exp_mul_I_mul_pow_mul_one_add_cpow_Ioi 0 (a - 1)
      (z := W * cexp (-(θ * I))) hθ (by rwa [hW'])).congr_fun (fun r _ => ?_) measurableSet_Ioi
    have he : -(W * cexp (-(θ * I))) * (r * cexp (θ * I)) = -(W * r) := by
      linear_combination -(r : ℂ) * hW'
    simp only [he, pow_zero, mul_one, smul_eq_mul]
  have hright := ((((differentiable_id.const_mul a).sub differentiable_exp).cexp).differentiableOn
    (s := TauCeti.rayLaplaceDomain 0 θ)).mul hray
  have hmem₀ : (-θ * I : ℂ) ∈ TauCeti.rayLaplaceDomain 0 θ := by
    rw [hdom, mem_ofPred_eq]
    simpa using half_pos Real.pi_pos
  refine ((differentiable_upperIncompleteGammaLog a).differentiableOn.analyticOnNhd
    hopen).eqOn_of_preconnected_of_eventuallyEq (hright.analyticOnNhd hopen) hconn hmem₀ ?_
    (hdom ▸ hw : w ∈ TauCeti.rayLaplaceDomain 0 θ)
  -- near `u = -iθ`, on the principal sheet, they agree
  have hsheet : ∀ᶠ u : ℂ in 𝓝 (-θ * I : ℂ), |u.im| < π :=
    (continuous_im.abs.tendsto _).eventually_lt_const (by simpa using hθ)
  filter_upwards [hsheet, hopen.mem_nhds hmem₀] with u hu huθ
  exact upperIncompleteGammaLog_eq_exp_mul_rayLaplace_of_abs_im_lt a hθ hu
    (TauCeti.mem_rayLaplaceDomain.1 huθ).1

/-- **DLMF 8.6.5**: `Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−zt} (1 + t)^{a−1} dt` for `Re z > 0` and
every `a`. -/
theorem upperIncompleteGamma_eq_cpow_mul_exp_neg_mul_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z =
      z ^ a * cexp (-z) * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * (1 + t) ^ (a - 1) := by
  have h := kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma a (Or.inl hz)
  rw [kummerLaplace_eq_integral_of_re_pos 0 (a - 1) hz] at h
  simp only [pow_zero, mul_one, neg_mul] at h
  have hz0 : z ^ a ≠ 0 := by simp [cpow_eq_zero_iff, slitPlane_ne_zero (Or.inl hz)]
  rw [h, cpow_neg, exp_neg]
  field_simp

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

/-- **An elementary bound on the sheet `|Im w| < π/2`.** For `z = e^w` with `Re z > c`, where
`c ≥ max (Re a − 1) 0`, `|Γ(a, z)| ≤ |z^a e^{−z}| / (Re z − c)`. Unlike
`Complex.norm_exp_mul_upperIncompleteGammaLog_le` it applies to every `a`, and its constant does
not grow with `Im a`. -/
theorem norm_upperIncompleteGammaLog_le {a w : ℂ} {c : ℝ} (hc : 0 ≤ c) (hac : a.re - 1 ≤ c)
    (hw : |w.im| < π / 2) (hcw : c < (cexp w).re) :
    ‖upperIncompleteGammaLog a w‖ ≤ ‖cexp (a * w - cexp w)‖ * ((cexp w).re - c)⁻¹ := by
  rw [upperIncompleteGammaLog_eq_exp_mul_rayLaplace a (θ := 0) (by simpa using Real.pi_pos)
    (by simpa using hw), norm_mul, TauCeti.rayLaplace_def]
  simp only [ofReal_zero, zero_mul, exp_zero, one_mul, add_zero, mul_one, smul_eq_mul]
  have hx : 0 < (cexp w).re - c := sub_pos.2 hcw
  have hval : ∫ r in Ioi (0 : ℝ), Real.exp (-((cexp w).re - c) * r) = ((cexp w).re - c)⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  rw [← hval]
  gcongr
  refine norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi 0 hx) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hcast : (1 + r : ℂ) = ((1 + r : ℝ) : ℂ) := by push_cast; rfl
  -- `(1 + r)^{Re a − 1} ≤ (1 + r)^c ≤ e^{cr}`
  have hpow : (1 + r) ^ (a.re - 1) ≤ Real.exp (c * r) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hac).trans ?_
    rw [mul_comm c, Real.exp_mul]
    exact Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp r]) hc
  rw [norm_mul, norm_exp, hcast, norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, one_re, neg_re,
    re_mul_ofReal]
  calc _ ≤ Real.exp (-((cexp w).re * r)) * Real.exp (c * r) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

end Complex
