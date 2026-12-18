/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.RealIntegral

/-!
# The Gaussian integral of `Ai`

For `z` in the slit plane `|arg z| < π`, with `ζ = (2/3) z^(3/2)` and principal powers
(DLMF 9.5.7),
`Ai(z) = (e^(-ζ)/π) ∫₀^∞ exp(-z^(1/2) t²) cos(t³/3) dt`,
where the integral converges absolutely because `Re z^(1/2) > 0`.

## Main results

* `TauCeti.integrable_cexp_neg_mul_sq_mul_cos_cube_div_three`: for `Re s > 0`,
  `t ↦ exp(-s t²) cos(t³/3)` is integrable on `ℝ`.
* `TauCeti.airyAi_eq_gaussian_cos_integral`: DLMF 9.5.7.

For `x = c² > 0` the improper cosine integral `π Ai(x) = ∫₀^∞ cos(t³/3 + x t) dt`
(`TauCeti.airyAi_cos_integral`, DLMF 9.5.1) is written as half of
`∫_{-∞}^∞ exp(i(v³/3 + x v)) dv`, and the line of integration is shifted to `Im v = c` by
Cauchy's theorem on the rectangles `[-R, R] × [0, c]`, whose vertical sides vanish as `R → ∞`
by dominated convergence. On the shifted line the integrand is
`e^(-ζ) exp(-c t²) exp(i t³/3)`, which gives the formula on the positive axis; both sides are
holomorphic on the slit plane, so they agree there by the identity theorem.

## References

* NIST Digital Library of Mathematical Functions, §9.5(ii), <https://dlmf.nist.gov/9.5.ii>.

The line shift and the continuation to the slit plane are adapted from B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/Airy/IntegralRepresentations.lean`
(`IntegralRepresentation.gauss_real`, `IntegralRepresentation.gauss_rectangle`,
`IntegralRepresentation.vertical_bound`, `IntegralRepresentation.oscillatory_shift`,
`IntegralRepresentation.norm_gauss_cos_le`, `IntegralRepresentation.integrable_gauss_cos`,
`airyAi_gaussian_cos_integral`); here the rectangle is closed by Mathlib's Cauchy theorem
instead of a primitive, and the vertical sides by dominated convergence.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The Gaussian-cosine integrand is bounded by the Gaussian. -/
private theorem norm_cexp_neg_mul_sq_mul_cos_le (s : ℂ) (t : ℝ) :
    ‖cexp (-s * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3)‖ ≤ Real.exp (-s.re * t ^ 2) := by
  have hc : ‖Complex.cos ((t : ℂ) ^ 3 / 3)‖ ≤ 1 := by
    rw [show (t : ℂ) ^ 3 / 3 = ((t ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have he : ‖cexp (-s * (t : ℂ) ^ 2)‖ = Real.exp (-s.re * t ^ 2) := by
    rw [norm_exp, show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal, neg_re]
  rw [norm_mul, he]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hc

/-- For `Re s > 0`, `t ↦ exp(-s t²) cos(t³/3)` is integrable on `ℝ`. -/
theorem integrable_cexp_neg_mul_sq_mul_cos_cube_div_three {s : ℂ} (hs : 0 < s.re) :
    Integrable fun t : ℝ ↦ cexp (-s * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3) :=
  (integrable_exp_neg_mul_sq hs).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall (norm_cexp_neg_mul_sq_mul_cos_le s))

/-- The entire integrand `exp(i(v³/3 + x v))` of the cosine integral of `Ai`. -/
private noncomputable def airyOsc (x : ℝ) (v : ℂ) : ℂ := cexp (I * (v ^ 3 / 3 + x * v))

private theorem differentiable_airyOsc (x : ℝ) : Differentiable ℂ (airyOsc x) := by
  unfold airyOsc
  fun_prop

/-- The modulus of `airyOsc x` at `s + y i`. -/
private theorem norm_airyOsc (x s y : ℝ) :
    ‖airyOsc x (s + y * I)‖ = Real.exp (-(s ^ 2 * y) + y ^ 3 / 3 - x * y) := by
  rw [airyOsc, norm_exp]
  congr 1
  simp only [mul_re, I_re, I_im, add_im, div_ofNat_im, mul_im, ofReal_re, ofReal_im, add_re,
    div_ofNat_re, zero_mul, one_mul, pow_succ, pow_zero, mul_one]
  ring

/-- `airyOsc x t + airyOsc x (-t) = 2 cos(t³/3 + x t)` on the real axis. -/
private theorem airyOsc_add_airyOsc_neg (x t : ℝ) :
    airyOsc x t + airyOsc x (-t : ℝ) = 2 * (Real.cos (t ^ 3 / 3 + x * t) : ℂ) := by
  rw [airyOsc, airyOsc, ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- On the line `Im v = c`, with `x = c²`, the integrand is a Gaussian times a phase. -/
private theorem airyOsc_add_airyOsc_neg_shift (c t : ℝ) :
    airyOsc (c ^ 2) (t + c * I) + airyOsc (c ^ 2) ((-t : ℝ) + c * I) =
      2 * cexp (-(2 / 3 * (c : ℂ) ^ 3)) *
        (cexp (-(c : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3)) := by
  have e (u : ℂ) : airyOsc (c ^ 2) (u + c * I) =
      cexp (-(2 / 3 * (c : ℂ) ^ 3) + -(c : ℂ) * u ^ 2 + u ^ 3 / 3 * I) := by
    rw [airyOsc]
    congr 1
    push_cast
    linear_combination (u ^ 2 * c + u * c ^ 2 * I + c ^ 3 * (I ^ 2 + 2) / 3) * I_sq
  push_cast
  rw [e, e, Complex.cos, exp_add, exp_add, exp_add, exp_add]
  ring_nf

/-- Symmetrisation of an integral over `[-R, R]`. -/
private theorem intervalIntegral_neg_eq (g : ℝ → ℂ) (hg : Continuous g) (R : ℝ) :
    ∫ a in (-R)..R, g a = ∫ a in (0 : ℝ)..R, (g a + g (-a)) := by
  rw [intervalIntegral.integral_add (f := g) (g := fun a ↦ g (-a)) (hg.intervalIntegrable _ _)
    ((hg.comp continuous_neg).intervalIntegrable _ _), intervalIntegral.integral_comp_neg,
    neg_zero, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

/-- The vertical sides of the rectangle `[-R, R] × [0, c]` do not contribute as `R → ∞`. -/
private theorem tendsto_integral_airyOsc_vertical {x c : ℝ} (hc : 0 ≤ c)
    {s : ℝ → ℝ} (hs : Tendsto (fun R ↦ s R ^ 2) atTop atTop) :
    Tendsto (fun R ↦ ∫ y in (0 : ℝ)..c, airyOsc x (s R + y * I)) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (f := fun _ ↦ (0 : ℂ)) (a := 0) (b := c) (l := atTop)
    (F := fun R y ↦ airyOsc x (s R + y * I)) (fun y ↦ Real.exp (y ^ 3 / 3 - x * y))
    (Eventually.of_forall fun R ↦ Continuous.aestronglyMeasurable
      ((differentiable_airyOsc x).continuous.comp (by fun_prop)))
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun y hy ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Eventually.of_forall fun y hy ↦ ?_)
  · simpa using h
  · rw [uIoc_of_le hc] at hy
    rw [norm_airyOsc]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonneg (sq_nonneg (s R)) hy.1.le]
  · rw [uIoc_of_le hc] at hy
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_airyOsc]
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 := tendsto_atBot_add_const_right _ (y ^ 3 / 3 - x * y)
      (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hy.1))
    refine h1.congr fun R ↦ ?_
    ring

/-- The Gaussian integral of `Ai` at the positive real point `c²`: the line of the cosine
integral `Im v = 0` is shifted to `Im v = c`. -/
private theorem airyAi_ofReal_sq_eq {c : ℝ} (hc : 0 < c) :
    airyAi ((c ^ 2 : ℝ) : ℂ) = cexp (-(2 / 3 * (c : ℂ) ^ 3)) / π *
      ∫ t in Ioi (0 : ℝ), cexp (-(c : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3) := by
  set k : ℝ → ℂ := fun t ↦ cexp (-(c : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3)
  have hosc := (differentiable_airyOsc (c ^ 2)).continuous
  have hrect (R : ℝ) : (∫ a in (-R)..R, airyOsc (c ^ 2) a) -
      ∫ a in (-R)..R, airyOsc (c ^ 2) (a + c * I) =
        -(I * ∫ y in (0 : ℝ)..c, airyOsc (c ^ 2) (R + y * I)) +
          I * ∫ y in (0 : ℝ)..c, airyOsc (c ^ 2) ((-R : ℝ) + y * I) := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn (airyOsc (c ^ 2))
      ((-R : ℝ) : ℂ) (R + c * I) (differentiable_airyOsc _).differentiableOn
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, zero_add, add_zero, ofReal_zero, zero_mul, smul_eq_mul] at h
    linear_combination h
  have hbot : Tendsto (fun R : ℝ ↦ ∫ a in (-R)..R, airyOsc (c ^ 2) a) atTop
      (𝓝 (2 * (π * airyAi ((c ^ 2 : ℝ) : ℂ)))) := by
    have h := ((continuous_ofReal.tendsto _).comp (airyAi_cos_integral (c ^ 2))).const_mul 2
    rw [Function.comp_def, ofReal_mul, Real.ofReal_real_airyAi] at h
    refine h.congr fun R ↦ ?_
    have e := intervalIntegral_neg_eq (fun a : ℝ ↦ airyOsc (c ^ 2) a)
      (hosc.comp continuous_ofReal) R
    dsimp only at e ⊢
    rw [e, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun a _ ↦ (airyOsc_add_airyOsc_neg _ a).symm
  have htop : Tendsto (fun R : ℝ ↦ ∫ a in (-R)..R, airyOsc (c ^ 2) (a + c * I)) atTop
      (𝓝 (2 * cexp (-(2 / 3 * (c : ℂ) ^ 3)) * ∫ t in Ioi (0 : ℝ), k t)) := by
    have hk : Integrable k := integrable_cexp_neg_mul_sq_mul_cos_cube_div_three (by simpa using hc)
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hk.integrableOn tendsto_id).const_mul
      _).congr fun R ↦ ?_
    have e := intervalIntegral_neg_eq (fun a : ℝ ↦ airyOsc (c ^ 2) (a + c * I))
      (hosc.comp (by fun_prop)) R
    dsimp only [id] at e ⊢
    rw [e, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun a _ ↦ (airyOsc_add_airyOsc_neg_shift c a).symm
  have hver := ((tendsto_integral_airyOsc_vertical (x := c ^ 2) hc.le (s := fun R ↦ R)
    (tendsto_pow_atTop two_ne_zero)).const_mul I).neg.add
    ((tendsto_integral_airyOsc_vertical (x := c ^ 2) hc.le (s := fun R ↦ -R)
      (by simp)).const_mul I)
  have h := tendsto_nhds_unique (hbot.sub htop) (hver.congr fun R ↦ (hrect R).symm)
  simp only [mul_zero, neg_zero, add_zero] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hπ]
  linear_combination h / 2

/-- The Gaussian-cosine integral is holomorphic in `z` on the slit plane. -/
private theorem analyticOnNhd_integral_gaussian_cos : AnalyticOnNhd ℂ (fun w : ℂ ↦
    ∫ t in Ioi (0 : ℝ), cexp (-w ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3))
    slitPlane := by
  refine analyticOnNhd_integral_of_dominated isOpen_slitPlane
    (fun w _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (fun w hw ↦ ?_)
    (Eventually.of_forall fun t w hw ↦ ((((differentiableAt_id.cpow_const hw).neg.mul_const
      _).cexp).mul_const _).differentiableWithinAt)
  have hpos := (cpow_one_half_re_pos_iff w).mpr hw
  have hcont : ContinuousAt (fun v : ℂ ↦ (v ^ (1 / 2 : ℂ)).re) w :=
    continuous_re.continuousAt.comp (continuousAt_cpow_const hw)
  refine ⟨_, hcont.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hpos)),
    fun t ↦ Real.exp (-((w ^ (1 / 2 : ℂ)).re / 2) * t ^ 2),
    (integrable_exp_neg_mul_sq (half_pos hpos)).integrableOn,
    Eventually.of_forall fun t v hv ↦ (norm_cexp_neg_mul_sq_mul_cos_le _ t).trans ?_⟩
  simp only [mem_preimage, mem_Ioi] at hv
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])

/-- **The Gaussian integral of `Ai`** (DLMF 9.5.7). For `z` in the slit plane `|arg z| < π`,
writing `ζ = (2/3) z^(3/2)` with principal powers,
`Ai(z) = (e^(-ζ)/π) ∫₀^∞ exp(-z^(1/2) t²) cos(t³/3) dt`; the integral converges absolutely
(`TauCeti.integrable_cexp_neg_mul_sq_mul_cos_cube_div_three`, since `Re z^(1/2) > 0`). -/
theorem airyAi_eq_gaussian_cos_integral {z : ℂ} (hz : z ∈ slitPlane) :
    airyAi z = cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / π *
      ∫ t in Ioi (0 : ℝ),
        cexp (-z ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3) := by
  have hG : AnalyticOnNhd ℂ (fun w : ℂ ↦ cexp (-((2 / 3 : ℂ) * w ^ (3 / 2 : ℂ))) / π *
      ∫ t in Ioi (0 : ℝ), cexp (-w ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3))
      slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_slitPlane
    exact ((((differentiableAt_id.cpow_const hw).const_mul _).neg.cexp.div_const _).mul
      (analyticOnNhd_integral_gaussian_cos w hw).differentiableAt).differentiableWithinAt
  have hlim : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦ by
      simpa using (show (1 : ℝ) < x from hx).ne'
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (f := airyAi)
    (fun w _ ↦ differentiable_airyAi.analyticAt w) hG
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane (hlim.frequently (Eventually.frequently ?_)) hz
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h := airyAi_ofReal_sq_eq (Real.sqrt_pos.mpr hx0)
  rw [Real.sq_sqrt hx0.le] at h
  have h12 : (x : ℂ) ^ (1 / 2 : ℂ) = (√x : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx0.le,
      Real.sqrt_eq_rpow]
  have h32 : (x : ℂ) ^ (3 / 2 : ℂ) = (√x : ℂ) ^ 3 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx0.le,
      Real.sqrt_eq_rpow, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  rw [h, h12, h32]

end TauCeti
