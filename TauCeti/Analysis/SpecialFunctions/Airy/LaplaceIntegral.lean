/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Airy.CubicIntegral
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros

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

For `z` in the sector, `|arg ζ| = (3/2) |arg z| < π`, so `ζ` lies in the slit plane, where the
integral is holomorphic in `ζ`
(`Complex.analyticOnNhd_integral_exp_neg_mul_cpow_mul_two_add_div_cpow_Ioi`). Both sides are
therefore holomorphic on the sector, which is connected, and the identity theorem extends the
formula from the positive axis.

At `|arg z| = 2π/3` the variable `ζ` reaches the negative axis and the kernel is singular on the
path. Rotating the path to a ray `arg t = θ` continues the formula to `|(3/2) arg z + θ| < π/2`,
again by the identity theorem, since `Ai` is entire. With `|θ| < π` these sectors exhaust
`|arg z| < π`. As the power `(2ζ)^{5/6}` in it is no longer the principal one for `|arg z| > 2π/3`,
the rotated formula is written in the logarithm `w` of `z`.

## Main results

* `TauCeti.airyAi_laplace_integral`: DLMF 9.5.8 for `z ≠ 0`, `|arg z| < 2π/3`.
* `TauCeti.airyAi_eq_integral_one_add_mul`: the same integral written with the kernel
  `(1 + t/(2ζ))^{-1/6}`, as `e^{-ζ}/(2√π z^{1/4} Γ(5/6))` times its Laplace integral.
* `TauCeti.airyAi_exp_eq_rayLaplace`: the Laplace integral along a rotated ray, for `z = e^w`.

## References

* NIST Digital Library of Mathematical Functions, §2.4(i) and equations 9.5.8 and 10.32.8,
  <https://dlmf.nist.gov/2.4.i>, <https://dlmf.nist.gov/9.5>, <https://dlmf.nist.gov/10.32>.
-/

public section

open Real Set MeasureTheory Filter Topology
open Complex hiding exp continuous_exp

namespace TauCeti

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
  have hL := Complex.analyticOnNhd_integral_exp_neg_mul_cpow_mul_two_add_div_cpow_Ioi
    (a := 1 / 3) (by norm_num)
  rw [show (1 / 3 : ℂ) - 1 / 2 = -(1 / 6) by norm_num] at hL
  have hF : AnalyticOnNhd ℂ airyAiLaplace S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hSo
    obtain ⟨hw₁, hw₂⟩ := hSs w hw
    have hζ : DifferentiableAt ℂ (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ (3 / 2 : ℂ)) w :=
      (differentiableAt_const _).mul (differentiableAt_id.cpow_const hw₁)
    exact ((((hζ.neg.cexp).mul (hζ.cpow_const hw₂)).div_const _).mul
      ((hL _ hw₂).differentiableAt.comp w hζ)) |>.differentiableWithinAt
  have hlim : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦ by
      simpa using (show (1 : ℝ) < x from hx).ne'
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (f := airyAi)
    (fun w _ ↦ differentiable_airyAi.analyticAt w) hF
    isPreconnected_setOf_abs_arg_lt_and_lt_norm (z₀ := 1) ⟨by simp [pi_pos], by simp⟩
    (hlim.frequently (Eventually.frequently ?_)) ⟨harg, norm_pos_iff.2 hz⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  exact airyAi_ofReal_eq_airyAiLaplace (zero_lt_one.trans hx)

/-! ### The Laplace integral as a binomial kernel -/

/-- The constant `(2/3)^{-1/6} 2^{-1/6} / 48^{1/6} = 1/2`. -/
private theorem two_thirds_cpow_mul_two_cpow_div_cpow :
    (((2 / 3 : ℝ) : ℂ) ^ (-(1 / 6) : ℂ) * (2 : ℂ) ^ (-(1 / 6) : ℂ)) / (48 : ℂ) ^ (1 / 6 : ℂ) =
      1 / 2 := by
  have hr : (2 / 3 : ℝ) ^ (-(1 / 6) : ℝ) * (2 : ℝ) ^ (-(1 / 6) : ℝ) / (48 : ℝ) ^ (1 / 6 : ℝ) =
      1 / 2 := by
    rw [div_eq_iff (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num),
      show (2 / 3 * 2 : ℝ) = 48⁻¹ * 2 ^ (6 : ℝ) by norm_num,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_mul (by norm_num), Real.rpow_neg (by norm_num)]
    norm_num
    field_simp
  have hc (x y : ℝ) (hx : 0 ≤ x) : (x : ℂ) ^ (y : ℂ) = ((x ^ y : ℝ) : ℂ) :=
    (ofReal_cpow hx y).symm
  have e1 := hc (2 / 3) (-(1 / 6)) (by norm_num)
  have e2 := hc 2 (-(1 / 6)) (by norm_num)
  have e48 := hc 48 (1 / 6) (by norm_num)
  push_cast at e1 e2 e48
  rw [show ((2 / 3 : ℝ) : ℂ) = 2 / 3 by push_cast; ring, e1, e2, e48, ← ofReal_mul,
    ← ofReal_div, hr]
  norm_num

/-- In the sector `|arg z| < 2π/3`, the Laplace integral of `Ai` (DLMF 9.5.8) is
`e^{-ζ}/(2√π z^{1/4} Γ(5/6))` times the Laplace integral of the kernel
`t ↦ (1 + t/(2ζ))^{-1/6}`. -/
theorem airyAi_eq_integral_one_add_mul {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| < 2 * π / 3) :
    airyAi z = cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / (2 * √π * z ^ (1 / 4 : ℂ)) /
        Complex.Gamma (5 / 6) *
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ ((5 / 6 : ℂ) - 1) *
        (1 + (2 * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)))⁻¹ * t) ^ (-(1 / 6) : ℂ) := by
  set ζ := (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) with hζ
  have hmem : arg z * (3 / 2 : ℝ) ∈ Ioc (-π) π := by
    constructor <;> linarith [abs_lt.1 harg]
  -- `ζ^{-1/6} = (2/3)^{-1/6} z^{-1/4}` in the sector
  have hζpow : ζ ^ (-(1 / 6) : ℂ) = ((2 / 3 : ℝ) : ℂ) ^ (-(1 / 6) : ℂ) * (z ^ (1 / 4 : ℂ))⁻¹ := by
    have h := ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc (a := 2 / 3) (by norm_num) hmem
      (-(1 / 6) : ℂ)
    rw [← cpow_neg]
    push_cast at h ⊢
    rw [hζ, h]
    norm_num
  -- the kernel of `integral_two_add_div_cpow`, with `t/(2ζ)` written `(2ζ)⁻¹ t`
  have hker : (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(1 / 6) : ℂ) *
      (1 + (t : ℂ) / (2 * ζ)) ^ (-(1 / 6) : ℂ)) = fun t : ℝ ↦ (Real.exp (-t) : ℂ) *
      (t : ℂ) ^ (-(1 / 6) : ℂ) * (1 + (2 * ζ)⁻¹ * t) ^ (-(1 / 6) : ℂ) := by
    simp_rw [div_eq_inv_mul]
  rw [airyAi_laplace_integral hz harg, ← hζ, show (5 / 6 : ℂ) - 1 = -(1 / 6) by norm_num,
    integral_two_add_div_cpow, hker, hζpow]
  have hc := two_thirds_cpow_mul_two_cpow_div_cpow
  have h48 : (48 : ℂ) ^ (1 / 6 : ℂ) ≠ 0 := by simp
  have hΓ : Complex.Gamma (5 / 6) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hz4 : z ^ (1 / 4 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [div_eq_iff h48] at hc
  generalize (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(1 / 6) : ℂ) *
    (1 + (2 * ζ)⁻¹ * t) ^ (-(1 / 6) : ℂ)) = I
  field_simp
  linear_combination I * 2 * hc

/-! ### The Laplace integral along a rotated ray -/

/-- The imaginary part of `s = log (4/3) + (3/2) w`, the logarithm of `2ζ`. -/
private theorem im_log_add_three_halves_mul (w : ℂ) :
    (Real.log (4 / 3) + 3 / 2 * w : ℂ).im = 3 / 2 * w.im := by
  rw [add_im, ofReal_im, zero_add, mul_im]
  norm_num

/-- The strip `|(3/2) Im w + θ| < π/2` is convex. -/
private theorem convex_setOf_abs_three_halves_mul_im_add_lt (θ : ℝ) :
    Convex ℝ {w : ℂ | |3 / 2 * w.im + θ| < π / 2} := by
  convert (convex_halfSpace_im_gt (2 / 3 * (-(π / 2) - θ))).inter
    (convex_halfSpace_im_lt (2 / 3 * (π / 2 - θ))) using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The right-hand side of the rotated Laplace integral of `airyAi` at `e^w`, with
`ζ = (2/3) e^{3w/2}` and `s = log (4/3) + (3/2) w`. -/
private noncomputable def airyAiRayLaplace (θ : ℝ) (w : ℂ) : ℂ :=
  cexp (-((2 / 3 : ℂ) * cexp (3 / 2 * w))) / (2 * √π * cexp (w / 4)) / Complex.Gamma (5 / 6) *
    (cexp (5 / 6 * (Real.log (4 / 3) + 3 / 2 * w)) *
      rayLaplace (fun t ↦ t ^ ((5 / 6 : ℂ) - 1) * (1 + t) ^ (-(1 / 6) : ℂ)) θ
        (Real.log (4 / 3) + 3 / 2 * w))

/-- The rotated Laplace integral is holomorphic on its strip. -/
private theorem differentiableOn_airyAiRayLaplace (θ : ℝ) :
    DifferentiableOn ℂ (airyAiRayLaplace θ) {w | |3 / 2 * w.im + θ| < π / 2} := by
  have hray : DifferentiableOn ℂ (fun w : ℂ ↦
      rayLaplace (fun t ↦ t ^ ((5 / 6 : ℂ) - 1) * (1 + t) ^ (-(1 / 6) : ℂ)) θ
        (Real.log (4 / 3) + 3 / 2 * w)) {w | |3 / 2 * w.im + θ| < π / 2} :=
    (Complex.differentiableOn_rayLaplace_cpow_mul_one_add_cpow (5 / 6) (-(1 / 6)) θ).comp
      (by fun_prop) fun w hw ↦ by rwa [mem_ofPred_eq, im_log_add_three_halves_mul]
  have hne (w : ℂ) : 2 * √π * cexp (w / 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 pi_pos).ne'))
      (Complex.exp_ne_zero _)
  have hpre : Differentiable ℂ fun w : ℂ ↦ cexp (-((2 / 3 : ℂ) * cexp (3 / 2 * w))) /
      (2 * √π * cexp (w / 4)) / Complex.Gamma (5 / 6) := by
    fun_prop (disch := exact hne _)
  exact hpre.differentiableOn.mul
    ((by fun_prop : Differentiable ℂ fun w : ℂ ↦
      cexp (5 / 6 * (Real.log (4 / 3) + 3 / 2 * w))).differentiableOn.mul hray)

/-- For `|Im w| < 2π/3` the rotated Laplace integral is the Laplace integral of
`airyAi_eq_integral_one_add_mul`. -/
private theorem airyAi_exp_eq_airyAiRayLaplace_of_abs_im_lt {θ : ℝ} (hθ : |θ| < π) {w : ℂ}
    (hw : |w.im| < 2 * π / 3) (hwθ : |3 / 2 * w.im + θ| < π / 2) :
    airyAi (cexp w) = airyAiRayLaplace θ w := by
  have hw' := abs_lt.1 hw
  have hlog : log (cexp w) = w := log_exp (by linarith [pi_pos]) (by linarith [pi_pos])
  have hcpow (c : ℂ) : cexp w ^ c = cexp (c * w) := by
    rw [cpow_def_of_ne_zero (Complex.exp_ne_zero w), hlog, mul_comm]
  have hexp : cexp (-(Real.log (4 / 3) + 3 / 2 * w)) =
      (2 * ((2 / 3 : ℂ) * cexp (3 / 2 * w)))⁻¹ := by
    rw [Complex.exp_neg, Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num)]
    push_cast
    ring
  have him : |(Real.log (4 / 3) + 3 / 2 * w : ℂ).im| < π := by
    rw [im_log_add_three_halves_mul]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [airyAi_eq_integral_one_add_mul (Complex.exp_ne_zero w) (by rwa [← log_im, hlog]),
    airyAiRayLaplace, Complex.rayLaplace_cpow_mul_one_add_cpow_eq_integral _ _ hθ him
      (by rwa [im_log_add_three_halves_mul]), hexp, hcpow, hcpow,
    ← mul_assoc (cexp (5 / 6 * _)), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
    show 1 / 4 * w = w / 4 by ring]

/-- **The Laplace integral for `Ai` along a rotated ray.** At `z = e^w`, with
`ζ = (2/3) e^{3w/2}` and `s = log (4/3) + (3/2) w`, so that `e^s = 2ζ`, and for a direction
`|θ| < π`,
`Ai(z) = e^{-ζ} / (2√π z^{1/4} Γ(5/6)) (2ζ)^{5/6} ∫₀^{∞ e^{iθ}} e^{-2ζt} t^{-1/6} (1 + t)^{-1/6} dt`
whenever `|(3/2) Im w + θ| < π/2`. All powers of `z` and `ζ` are given by the logarithm `w`. The
rays together cover `|Im w| < π`, that is `|arg z| < π`, while DLMF 9.5.8 is restricted to
`|arg z| < 2π/3`. -/
theorem airyAi_exp_eq_rayLaplace {θ : ℝ} (hθ : |θ| < π) {w : ℂ}
    (hw : |3 / 2 * w.im + θ| < π / 2) :
    airyAi (cexp w) = cexp (-((2 / 3 : ℂ) * cexp (3 / 2 * w))) / (2 * √π * cexp (w / 4)) /
        Complex.Gamma (5 / 6) *
      (cexp (5 / 6 * (Real.log (4 / 3) + 3 / 2 * w)) *
        rayLaplace (fun t ↦ t ^ ((5 / 6 : ℂ) - 1) * (1 + t) ^ (-(1 / 6) : ℂ)) θ
          (Real.log (4 / 3) + 3 / 2 * w)) := by
  have hSo : IsOpen {w : ℂ | |3 / 2 * w.im + θ| < π / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  -- both sides are holomorphic on the strip and agree near its point `-(2/3)θ i`
  set w₀ : ℂ := ((-(2 / 3) * θ : ℝ) : ℂ) * I
  have hw₀ : w₀.im = -(2 / 3) * θ := by simp [w₀]
  have hw₀S : w₀ ∈ {w : ℂ | |3 / 2 * w.im + θ| < π / 2} := by
    rw [mem_ofPred_eq, hw₀, show 3 / 2 * (-(2 / 3) * θ) + θ = 0 by ring, abs_zero]
    positivity
  have hnear : ∀ᶠ w : ℂ in 𝓝 w₀, |w.im| < 2 * π / 3 := by
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    have := abs_lt.1 hθ
    rw [mem_ofPred_eq, hw₀, abs_lt]
    constructor <;> linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_airyAi.comp differentiable_exp).differentiableOn.analyticOnNhd hSo)
    ((differentiableOn_airyAiRayLaplace θ).analyticOnNhd hSo)
    (convex_setOf_abs_three_halves_mul_im_add_lt θ).isPreconnected hw₀S ?_ hw
  filter_upwards [hnear, hSo.mem_nhds hw₀S] with w hw₁ hw₂
  exact airyAi_exp_eq_airyAiRayLaplace_of_abs_im_lt hθ hw₁ hw₂

end TauCeti
