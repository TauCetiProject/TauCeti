/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.CubicIntegral
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.Sector.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Laplace integral for `Ai`

For `z ≠ 0` with `|arg z| < 2π/3`, writing `ζ = (2/3) z^{3/2}` (principal branch), Airy's
function has the Laplace integral representation (DLMF 9.5.8)

`Ai(z) = e^{-ζ} ζ^{-1/6} / (√π 48^{1/6} Γ(5/6)) ∫₀^∞ e^{-t} t^{-1/6} (2 + t/ζ)^{-1/6} dt`.

On the positive axis `Ai(x)` is a multiple of the Macdonald integral
`Q_{1/3}(x³/9) = ∫₀^∞ s^{-2/3} e^{-s - (x³/9)/s} ds`
(`TauCeti.airyAi_ofReal_eq_integral_cpow_mul_exp_neg_add_div_Ioi`), and `x³/9 = ζ²/4`. The Laplace
form of the Macdonald integral
(`Complex.integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_two_add`) at `a = 1/3` is the
identity for real `z > 0`, with `48^{1/6} = 2^{2/3} 3^{1/6}` absorbing the constants.

For `z` in the sector, `|arg ζ| = (3/2) |arg z| < π`, so `ζ` lies in the slit plane. There
`|arg (t/ζ)| = |arg ζ|`, which keeps `2 + t/ζ` away from zero locally uniformly in `ζ`, and the
integral is holomorphic in `ζ` by dominated differentiation. Both sides are therefore holomorphic
on the sector, which is connected, and the identity theorem extends the formula from the
positive axis.

## Main results

* `TauCeti.airyAi_laplace_integral`: DLMF 9.5.8 for `z ≠ 0`, `|arg z| < 2π/3`.

## References

* NIST Digital Library of Mathematical Functions, equations 9.5.8 and 10.32.8,
  <https://dlmf.nist.gov/9.5>, <https://dlmf.nist.gov/10.32>.
-/

public section

open Real Set MeasureTheory Filter Topology
open Complex hiding exp continuous_exp

namespace TauCeti

/-- For `w` in the slit plane and `t ≥ 0`, `2 + t/w` lies in the slit plane. -/
private theorem two_add_div_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    2 + (t : ℂ) / w ∈ slitPlane := by
  have h := ofReal_add_mem_slitPlane_of_mem_union (z := (t : ℂ) / w) (t := 2) ?_ two_pos
  · simpa using h
  rcases ht.eq_or_lt with rfl | ht
  · simp
  left
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have h : (t : ℂ) / w = ((t / normSq w : ℝ) : ℂ) * (starRingEnd ℂ) w := by
    rw [div_eq_mul_inv, inv_def]
    push_cast
    ring
  rw [h]
  exact ofReal_mul_mem_slitPlane (div_pos ht (normSq_pos.mpr hw0)) (conj_mem_slitPlane.mpr hw)

/-- For `w` in the slit plane and `t > 0`, `|arg (t/w)| = |arg w|`. -/
private theorem abs_arg_ofReal_div {w : ℂ} (hw : w ∈ slitPlane) {t : ℝ} (ht : 0 < t) :
    |((t : ℂ) / w).arg| = |w.arg| := by
  rw [div_eq_mul_inv, arg_ofReal_mul ht, arg_inv]
  simp [slitPlane_arg_ne_pi hw]

/-- The Laplace integral `w ↦ ∫₀^∞ e^{-t} t^{-1/6} (2 + t/w)^{-1/6} dt` is holomorphic on the slit
plane. Near a point `w₀` of the slit plane, `|arg (t/w)| = |arg w|` stays below some `π - δ`, so
`|2 + t/w| ≥ 2 sin (δ/2)` and the integrand is dominated by a multiple of `e^{-t} t^{-1/6}`. -/
private theorem analyticOnNhd_integral_two_add_div :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ),
      (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(1 / 6) : ℂ) * (2 + t / w) ^ (-(1 / 6) : ℂ)) slitPlane := by
  have hc : (-(1 / 6) : ℂ) = ((-(1 / 6) : ℝ) : ℂ) := by push_cast; ring
  refine analyticOnNhd_integral_of_dominated isOpen_slitPlane
    (fun w hw ↦ ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi)
    (fun w₀ hw₀ ↦ ?_) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ (Real.exp (-t) : ℂ)).continuousAt.mul
      ((continuousAt_ofReal_cpow_const t _ (Or.inr ht.ne')))).mul
      ((continuousAt_const.add (continuous_ofReal.continuousAt.div_const w)).cpow
        continuousAt_const (two_add_div_mem_slitPlane hw ht.le)) |>.continuousWithinAt
  · have harg₀ := abs_arg_lt_pi_of_mem_slitPlane hw₀
    set δ := (π - |arg w₀|) / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [abs_nonneg (arg w₀)])
    refine ⟨{w | w ∈ slitPlane ∧ |arg w| < π - δ},
      (isOpen_slitPlane_inter_abs_arg_lt _).mem_nhds ⟨hw₀, by linarith⟩,
      fun t ↦ Real.exp (-t) * t ^ (-(1 / 6) : ℝ) * (2 * Real.sin (δ / 2)) ^ (-(1 / 6) : ℝ),
      ?_, ?_⟩
    · convert (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5 / 6)).mul_const
        ((2 * Real.sin (δ / 2)) ^ (-(1 / 6) : ℝ)) using 4
      norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w ⟨hw, hwδ⟩
      have h2 : 2 * Real.sin (δ / 2) ≤ ‖2 + (t : ℂ) / w‖ := by
        have h := sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ0.le
          (by rw [abs_arg_ofReal_div hw ht]; exact hwδ.le) 2
        rw [add_comm]
        push_cast at h
        nlinarith [norm_nonneg ((t : ℂ) / w)]
      rw [norm_mul, norm_mul, hc, norm_cpow_real, norm_cpow_real, norm_real, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h2
        (by norm_num)) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    exact ((differentiableAt_const _).mul (((differentiableAt_const _).add
      ((differentiableAt_const _).div differentiableAt_id (slitPlane_ne_zero hw))).cpow_const
        (two_add_div_mem_slitPlane hw ht.le))).differentiableWithinAt

/-- For `z ≠ 0` with `|arg z| < 2π/3`, `(2/3) z^{3/2}` lies in the slit plane. -/
private theorem two_thirds_mul_cpow_mem_slitPlane {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| < 2 * π / 3) : (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) ∈ slitPlane := by
  have h := ofReal_mul_mem_slitPlane (c := 2 / 3) (by norm_num) (z := z ^ (3 / 2 : ℂ)) ?_
  · push_cast at h
    exact h
  rw [cpow_def_of_ne_zero hz]
  apply exp_mem_slitPlane_of_abs_im_lt
  have him : (log z * (3 / 2)).im = arg z * (3 / 2) := by
    rw [mul_im, log_im, log_re]
    norm_num
  rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  linarith

/-- The constant of the Laplace integral: `(√3/(2π)) 3^{-2/3} 2^{1/3} √π = 1/(√π 48^{1/6})`. -/
private theorem airyAi_laplace_const :
    √3 / (2 * π) * (3 : ℂ) ^ (-2 / 3 : ℂ) * (2 : ℂ) ^ (1 / 3 : ℂ) * √π =
      1 / (√π * (48 : ℂ) ^ (1 / 6 : ℂ)) := by
  have hr : √3 / (2 * π) * (3 : ℝ) ^ (-2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * √π =
      1 / (√π * (48 : ℝ) ^ (1 / 6 : ℝ)) := by
    have h48 : (48 : ℝ) ^ (1 / 6 : ℝ) = 2 ^ (2 / 3 : ℝ) * 3 ^ (1 / 6 : ℝ) := by
      rw [show (48 : ℝ) = 2 ^ (4 : ℝ) * 3 by norm_num, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : √3 * (3 : ℝ) ^ (-2 / 3 : ℝ) * 3 ^ (1 / 6 : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      norm_num
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) * 2 ^ (2 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    have hπ : √π * √π = π := Real.mul_self_sqrt pi_pos.le
    rw [h48, eq_div_iff (by positivity), show √3 / (2 * π) * (3 : ℝ) ^ (-2 / 3 : ℝ) *
        (2 : ℝ) ^ (1 / 3 : ℝ) * √π * (√π * (2 ^ (2 / 3 : ℝ) * 3 ^ (1 / 6 : ℝ))) =
        (√3 * (3 : ℝ) ^ (-2 / 3 : ℝ) * 3 ^ (1 / 6 : ℝ)) * ((2 : ℝ) ^ (1 / 3 : ℝ) *
          2 ^ (2 / 3 : ℝ)) * (√π * √π) / (2 * π) by ring, h3, h2, hπ]
    field_simp
  have hc (x y : ℝ) (hx : 0 ≤ x) : (x : ℂ) ^ (y : ℂ) = ((x ^ y : ℝ) : ℂ) :=
    (ofReal_cpow hx y).symm
  have e3 := hc 3 (-2 / 3) (by norm_num)
  have e2 := hc 2 (1 / 3) (by norm_num)
  have e48 := hc 48 (1 / 6) (by norm_num)
  push_cast at e3 e2 e48
  rw [e3, e2, e48]
  exact_mod_cast hr

/-- The right-hand side of the Laplace integral representation of `airyAi`. -/
private noncomputable def airyAiLaplace (w : ℂ) : ℂ :=
  cexp (-((2 / 3 : ℂ) * w ^ (3 / 2 : ℂ))) * ((2 / 3 : ℂ) * w ^ (3 / 2 : ℂ)) ^ (-(1 / 6) : ℂ) /
      (√π * (48 : ℂ) ^ (1 / 6 : ℂ) * Complex.Gamma (5 / 6)) *
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(1 / 6) : ℂ) *
      (2 + t / ((2 / 3 : ℂ) * w ^ (3 / 2 : ℂ))) ^ (-(1 / 6) : ℂ)

/-- The Laplace integral for `Ai` on the positive axis. -/
private theorem airyAi_ofReal_eq_airyAiLaplace {x : ℝ} (hx : 0 < x) :
    airyAi x = airyAiLaplace x := by
  set ζ : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ) with hζdef
  have hζ : 0 < ζ := by positivity
  have hζc : 2 / 3 * (x : ℂ) ^ (3 / 2 : ℂ) = (ζ : ℂ) := by
    rw [hζdef, ofReal_mul, ofReal_cpow hx.le]
    push_cast
    ring
  have hx3 : x ^ 3 / 9 = ζ ^ 2 / 4 := by
    rw [hζdef, mul_pow, ← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx.le]
    norm_num
    ring
  have e1 : ((1 / 3 : ℝ) : ℂ) - 1 / 2 = -(1 / 6) := by push_cast; ring
  have e2 : ((1 / 3 : ℝ) : ℂ) + 1 / 2 = 5 / 6 := by push_cast; ring
  have e3 : (1 : ℂ) - 2 * ((1 / 3 : ℝ) : ℂ) = 1 / 3 := by push_cast; ring
  simp only [airyAiLaplace]
  rw [hζc, airyAi_ofReal_eq_integral_cpow_mul_exp_neg_add_div_Ioi hx, hx3,
    Complex.integral_cpow_mul_exp_neg_add_div_Ioi_eq_integral_two_add
      (by rw [ofReal_re]; norm_num) hζ, e1, e2, e3, ofReal_exp, ofReal_neg]
  linear_combination (cexp (-ζ) * (ζ : ℂ) ^ (-(1 / 6) : ℂ) / Complex.Gamma (5 / 6) *
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(1 / 6) : ℂ) *
      (2 + t / (ζ : ℂ)) ^ (-(1 / 6) : ℂ)) * airyAi_laplace_const

/-- **Laplace integral for `Ai`** (DLMF 9.5.8). For `z ≠ 0` with `|arg z| < 2π/3`, writing
`ζ = (2/3) z^(3/2)`,
`Ai(z) = e^(-ζ) ζ^(-1/6) / (√π 48^(1/6) Γ(5/6)) ∫₀^∞ e^(-t) t^(-1/6) (2 + t/ζ)^(-1/6) dt`. -/
theorem airyAi_laplace_integral {z : ℂ} (hz : z ≠ 0) (harg : |arg z| < 2 * π / 3) :
    airyAi z = cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) *
          ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ (-(1 / 6) : ℂ) /
        (√π * (48 : ℂ) ^ (1 / 6 : ℂ) * Complex.Gamma (5 / 6)) *
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(1 / 6) : ℂ) *
        (2 + t / ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) ^ (-(1 / 6) : ℂ) := by
  set S : Set ℂ := {w | |arg w| < 2 * π / 3 ∧ 0 < ‖w‖}
  have hπ : 2 * π / 3 < π := by linarith [pi_pos]
  have hSs : ∀ w ∈ S, w ∈ slitPlane ∧ (2 / 3 : ℂ) * w ^ (3 / 2 : ℂ) ∈ slitPlane := fun w hw ↦
    ⟨mem_slitPlane_of_abs_arg_lt (hw.1.trans hπ) (norm_pos_iff.1 hw.2),
      two_thirds_mul_cpow_mem_slitPlane (norm_pos_iff.1 hw.2) hw.1⟩
  have hSo : IsOpen S := by
    convert isOpen_slitPlane_inter_abs_arg_lt (2 * π / 3) using 1
    ext w
    exact ⟨fun hw ↦ ⟨(hSs w hw).1, hw.1⟩,
      fun hw ↦ ⟨hw.2, norm_pos_iff.2 (slitPlane_ne_zero hw.1)⟩⟩
  have hF : AnalyticOnNhd ℂ airyAiLaplace S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hSo
    obtain ⟨hw₁, hw₂⟩ := hSs w hw
    have hζ : DifferentiableAt ℂ (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ (3 / 2 : ℂ)) w :=
      (differentiableAt_const _).mul (differentiableAt_id.cpow_const hw₁)
    exact ((((hζ.neg.cexp).mul (hζ.cpow_const hw₂)).div_const _).mul
      ((analyticOnNhd_integral_two_add_div _ hw₂).differentiableAt.comp w hζ))
      |>.differentiableWithinAt
  have hlim : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦ by
      simpa using (show (1 : ℝ) < x from hx).ne'
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (f := airyAi)
    (fun w _ ↦ differentiable_airyAi.analyticAt w) hF
    isPreconnected_setOf_abs_arg_lt_and_lt_norm (z₀ := 1) ⟨by simp [pi_pos], by simp⟩
    (hlim.frequently (Eventually.frequently ?_)) ⟨harg, norm_pos_iff.2 hz⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  exact airyAi_ofReal_eq_airyAiLaplace (zero_lt_one.trans hx)

end TauCeti
