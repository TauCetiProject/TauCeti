/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# The Poisson kernel of the vertical strip

For `u t : ℝ` put

`P(u, t) = sin (π u) / (2 (cosh (π t) - cos (π u)))`.

The map `z ↦ exp (π i z)` sends the vertical strip `{0 < re z < 1}` conformally onto the upper
half-plane, the left line `re z = 0` onto the positive half-axis and the right line `re z = 1`
onto the negative half-axis. Pulling the Poisson kernel of the upper half-plane back along it
gives, for a point `z = u + i v` of the strip, the densities `P(u, t - v)` on the left line and
`P(1 - u, t - v)` on the right line, with respect to the coordinate `t` of `j + i t`
(`TauCeti.stripPoissonKernel_eq_upperHalfPlanePoissonKernel` and
`TauCeti.stripPoissonKernel_one_sub_eq_upperHalfPlanePoissonKernel`). These are the kernels of
the Poisson representation of bounded holomorphic functions on the strip. In the complex method
of interpolation they bound `log ‖f θ‖` by the averages of the logarithms of the boundary norms of
`f` against `P(θ, ·)` and `P(1 - θ, ·)`, two measures of masses `1 - θ` and `θ`.

For `0 < u < 1` the kernel `P(u, ·)` is positive and even, and the function
`t ↦ arctan ((exp (π t) - cos (π u)) / sin (π u)) / π` is a primitive of it. Its limits at
`±∞` give the masses: the left density has mass `1 - u` and the right density mass `u`, which
add up to one. For every `u` the kernel is bounded by its value at `t = 0` and integrable, hence
in every `Lʳ(ℝ)` with `1 ≤ r ≤ ∞`.

## Main declarations

* `TauCeti.stripPoissonKernel`: the kernel `P(u, t)`.
* `TauCeti.stripPoissonKernel_pos`: `P(u, t) > 0` for `0 < u < 1`.
* `TauCeti.abs_stripPoissonKernel_le_abs_stripPoissonKernel_zero`: `|P(u, t)| ≤ |P(u, 0)|`.
* `TauCeti.integral_Iic_stripPoissonKernel`, `TauCeti.integral_Ioi_stripPoissonKernel`: the
  integrals of `P(u, ·)` over half-lines, for `0 < u < 1`.
* `TauCeti.integral_stripPoissonKernel`: `∫ P(u, t) dt = 1 - u` for `0 < u < 1`, and
  `TauCeti.integral_stripPoissonKernel_one_sub`: `∫ P(1 - u, t) dt = u`.
* `TauCeti.integrable_stripPoissonKernel`, `TauCeti.memLp_stripPoissonKernel`: `P(u, ·)` lies in
  `Lʳ(ℝ)` for every `u` and every `1 ≤ r ≤ ∞`.
* `TauCeti.stripPoissonKernel_eq_upperHalfPlanePoissonKernel`,
  `TauCeti.stripPoissonKernel_one_sub_eq_upperHalfPlanePoissonKernel`: the kernel is the pullback
  of the Poisson kernel of the upper half-plane under `z ↦ exp (π i z)`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3, where the kernels appear as
  `e^{-π t} sin (π u) / (sin² (π u) + (cos (π u) ∓ e^{-π t})²)`, which equals `P(u, t)` and
  `P(1 - u, t)`.
-/

public noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TauCeti

variable {u : ℝ}

/-- The **Poisson kernel of the vertical strip** `{0 < re z < 1}`,
`P(u, t) = sin (π u) / (2 (cosh (π t) - cos (π u)))`. For a point `u + i v` of the strip,
`P(u, t - v)` and `P(1 - u, t - v)`, as functions of `t`, are the Poisson kernel of the upper
half-plane pulled back along `w ↦ exp (π i w)` to the lines `re w = 0` and `re w = 1`
(`TauCeti.stripPoissonKernel_eq_upperHalfPlanePoissonKernel`,
`TauCeti.stripPoissonKernel_one_sub_eq_upperHalfPlanePoissonKernel`). -/
def stripPoissonKernel (u t : ℝ) : ℝ :=
  Real.sin (π * u) / (2 * (Real.cosh (π * t) - Real.cos (π * u)))

/-- The defining formula of `TauCeti.stripPoissonKernel`. -/
theorem stripPoissonKernel_def (u t : ℝ) :
    stripPoissonKernel u t = Real.sin (π * u) / (2 * (Real.cosh (π * t) - Real.cos (π * u))) := by
  rw [stripPoissonKernel]

/-- The kernel is even in the boundary coordinate. -/
@[simp]
theorem stripPoissonKernel_neg_right (u t : ℝ) :
    stripPoissonKernel u (-t) = stripPoissonKernel u t := by
  simp [stripPoissonKernel_def]

/-- The kernel is odd in the position coordinate. -/
@[simp]
theorem stripPoissonKernel_neg_left (u t : ℝ) :
    stripPoissonKernel (-u) t = -stripPoissonKernel u t := by
  simp [stripPoissonKernel_def, neg_div]

/-- The density on the right line: `P(1 - u, t) = sin (π u) / (2 (cosh (π t) + cos (π u)))`. -/
theorem stripPoissonKernel_one_sub (u t : ℝ) :
    stripPoissonKernel (1 - u) t =
      Real.sin (π * u) / (2 * (Real.cosh (π * t) + Real.cos (π * u))) := by
  rw [stripPoissonKernel_def, mul_one_sub, Real.sin_pi_sub, Real.cos_pi_sub, sub_neg_eq_add]

/-- If `sin (π u) ≠ 0`, then `cos (π u) < 1 ≤ cosh (π t)`, so the denominator is positive. -/
private theorem cosh_sub_cos_pos (hs : Real.sin (π * u) ≠ 0) (t : ℝ) :
    0 < Real.cosh (π * t) - Real.cos (π * u) := by
  have hc : Real.cos (π * u) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h ↦ hs ?_
    nlinarith [Real.sin_sq_add_cos_sq (π * u), sq_nonneg (Real.sin (π * u))]
  linarith [Real.one_le_cosh (π * t)]

/-- The kernel is continuous in the boundary coordinate. -/
@[fun_prop]
theorem continuous_stripPoissonKernel (u : ℝ) : Continuous (stripPoissonKernel u) := by
  rw [funext (stripPoissonKernel_def u)]
  by_cases hs : Real.sin (π * u) = 0
  · simp only [hs, zero_div]
    exact continuous_const
  exact continuous_const.div (by fun_prop) fun t ↦ by
    have := cosh_sub_cos_pos hs t
    positivity

/-- The kernel is nonnegative for `0 ≤ u ≤ 1`. -/
theorem stripPoissonKernel_nonneg (hu : u ∈ Icc 0 1) (t : ℝ) : 0 ≤ stripPoissonKernel u t := by
  rw [stripPoissonKernel_def]
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1, pi_pos])
    (by nlinarith [hu.2, pi_pos])) (mul_nonneg zero_le_two ?_)
  linarith [Real.one_le_cosh (π * t), Real.cos_le_one (π * u)]

/-- For `0 < u < 1`, `sin (π u) > 0`. -/
private theorem sin_pi_mul_pos (hu : u ∈ Ioo 0 1) : 0 < Real.sin (π * u) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hu.1, pi_pos]) (by nlinarith [hu.2, pi_pos])

private theorem stripPoissonKernel_pos_of_sin_pos (hs : 0 < Real.sin (π * u)) (t : ℝ) :
    0 < stripPoissonKernel u t := by
  rw [stripPoissonKernel_def]
  have := cosh_sub_cos_pos hs.ne' t
  positivity

/-- The kernel is positive for `0 < u < 1`. -/
theorem stripPoissonKernel_pos (hu : u ∈ Ioo 0 1) (t : ℝ) : 0 < stripPoissonKernel u t :=
  stripPoissonKernel_pos_of_sin_pos (sin_pi_mul_pos hu) t

/-- The kernel is largest at `t = 0`: `|P(u, t)| ≤ |P(u, 0)|`. -/
theorem abs_stripPoissonKernel_le_abs_stripPoissonKernel_zero (u t : ℝ) :
    |stripPoissonKernel u t| ≤ |stripPoissonKernel u 0| := by
  by_cases hs : Real.sin (π * u) = 0
  · simp [stripPoissonKernel_def, hs]
  have h₀ := cosh_sub_cos_pos hs 0
  have ht := cosh_sub_cos_pos hs t
  rw [mul_zero, Real.cosh_zero] at h₀
  simp only [stripPoissonKernel_def, mul_zero, Real.cosh_zero, abs_div, abs_mul, abs_two,
    abs_of_pos h₀, abs_of_pos ht]
  gcongr
  linarith [Real.one_le_cosh (π * t)]

/-! ### A primitive of the kernel -/

/-- The primitive `t ↦ arctan ((exp (π t) - cos (π u)) / sin (π u)) / π` of `P(u, ·)`. -/
private theorem hasDerivAt_arctan_div_pi (hs : Real.sin (π * u) ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun t ↦ arctan ((rexp (π * t) - Real.cos (π * u)) / Real.sin (π * u)) / π)
      (stripPoissonKernel u x) x := by
  have hd : HasDerivAt (fun t ↦ (rexp (π * t) - Real.cos (π * u)) / Real.sin (π * u))
      (rexp (π * x) * π / Real.sin (π * u)) x := by
    have := ((hasDerivAt_id x).const_mul π).exp
    simpa using (this.sub_const (Real.cos (π * u))).div_const (Real.sin (π * u))
  convert hd.arctan.div_const π using 1
  have hpos := cosh_sub_cos_pos hs x
  have hsc := Real.sin_sq_add_cos_sq (π * u)
  rw [stripPoissonKernel_def]
  generalize Real.sin (π * u) = s at hs hpos hsc ⊢
  generalize Real.cos (π * u) = c at hpos hsc ⊢
  rw [Real.cosh_eq, Real.exp_neg] at hpos ⊢
  have he := Real.exp_pos (π * x)
  generalize rexp (π * x) = e at he hpos ⊢
  -- a nonzero denominator for `field_simp`
  have : 1 + ((e - c) / s) ^ 2 ≠ 0 := by positivity
  field_simp
  have h2 : e ^ 2 + 1 - 2 * e * c ≠ 0 := by
    have : e ^ 2 + 1 - 2 * e * c = 2 * e * ((e + e⁻¹) / 2 - c) := by field_simp
    rw [this]
    positivity
  rw [div_eq_one_iff_eq h2]
  linear_combination hsc

/-- For `0 < u < 1`, `arctan (cos (π u) / sin (π u)) = π / 2 - π u`. -/
private theorem arctan_cos_div_sin (hu : u ∈ Ioo 0 1) :
    arctan (Real.cos (π * u) / Real.sin (π * u)) = π / 2 - π * u := by
  rw [← inv_div, ← Real.tan_eq_sin_div_cos, ← Real.tan_pi_div_two_sub,
    arctan_tan (by nlinarith [hu.2, pi_pos]) (by nlinarith [hu.1, pi_pos])]

private theorem tendsto_arctan_div_pi_atTop (hs : 0 < Real.sin (π * u)) :
    Tendsto (fun t ↦ arctan ((rexp (π * t) - Real.cos (π * u)) / Real.sin (π * u)) / π) atTop
      (𝓝 (1 / 2)) := by
  have h : Tendsto (fun t ↦ (rexp (π * t) - Real.cos (π * u)) / Real.sin (π * u)) atTop atTop := by
    simp_rw [sub_eq_add_neg]
    exact (tendsto_atTop_add_const_right _ _
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pi_pos))).atTop_div_const hs
  have := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp h).div_const π
  rwa [div_div_cancel_left₀ pi_ne_zero, ← one_div] at this

private theorem tendsto_arctan_div_pi_atBot (hu : u ∈ Ioo 0 1) :
    Tendsto (fun t ↦ arctan ((rexp (π * t) - Real.cos (π * u)) / Real.sin (π * u)) / π) atBot
      (𝓝 (u - 1 / 2)) := by
  have h : Tendsto (fun t ↦ (rexp (π * t) - Real.cos (π * u)) / Real.sin (π * u)) atBot
      (𝓝 ((0 - Real.cos (π * u)) / Real.sin (π * u))) :=
    ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot pi_pos)).sub_const _).div_const _
  have := ((continuous_arctan.tendsto _).comp h).div_const π
  rw [Function.comp_def, zero_sub, neg_div, arctan_neg, arctan_cos_div_sin hu] at this
  convert this using 2
  field_simp
  ring

private theorem integrable_stripPoissonKernel_of_sin_pos (hs : 0 < Real.sin (π * u)) :
    Integrable (stripPoissonKernel u) := by
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun n : ℕ ↦ -(n : ℝ))
    (b := fun n : ℕ ↦ (n : ℝ)) 1
    (fun n ↦ (continuous_stripPoissonKernel u).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n ↦ ?_)
  simp_rw [Real.norm_of_nonneg (stripPoissonKernel_pos_of_sin_pos hs _).le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_arctan_div_pi hs.ne' t)
    ((continuous_stripPoissonKernel u).intervalIntegrable _ _), div_sub_div_same,
    div_le_one pi_pos]
  linarith [arctan_lt_pi_div_two ((rexp (π * n) - Real.cos (π * u)) / Real.sin (π * u)),
    neg_pi_div_two_lt_arctan ((rexp (π * -n) - Real.cos (π * u)) / Real.sin (π * u))]

/-! ### Integrability and masses -/

/-- The kernel is integrable in the boundary coordinate, for every `u`. -/
theorem integrable_stripPoissonKernel (u : ℝ) : Integrable (stripPoissonKernel u) := by
  rcases lt_trichotomy (Real.sin (π * u)) 0 with hs | hs | hs
  · have h : stripPoissonKernel u = -stripPoissonKernel (-u) := by
      funext t
      simp
    rw [h]
    exact (integrable_stripPoissonKernel_of_sin_pos (by simpa using hs)).neg
  · have h : stripPoissonKernel u = 0 := funext fun t ↦ by simp [stripPoissonKernel_def, hs]
    rw [h]
    exact integrable_zero _ _ _
  · exact integrable_stripPoissonKernel_of_sin_pos hs

/-- The kernel lies in `Lʳ(ℝ)` for every `u` and every `1 ≤ r ≤ ∞`. -/
theorem memLp_stripPoissonKernel (u : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp (stripPoissonKernel u) r := by
  have htop : MemLp (stripPoissonKernel u) ∞ :=
    memLp_top_of_bound (continuous_stripPoissonKernel u).aestronglyMeasurable
      |stripPoissonKernel u 0|
      (ae_of_all _ (abs_stripPoissonKernel_le_abs_stripPoissonKernel_zero u))
  exact (memLp_one_iff_integrable.2 (integrable_stripPoissonKernel u)).of_le_of_le htop
    one_ne_zero hr le_top

/-- The integral of the kernel over a left half-line: for `0 < u < 1`,
`∫_{t ≤ x} P(u, t) dt = arctan ((exp (π x) - cos (π u)) / sin (π u)) / π + 1 / 2 - u`. -/
theorem integral_Iic_stripPoissonKernel (hu : u ∈ Ioo 0 1) (x : ℝ) :
    ∫ t in Iic x, stripPoissonKernel u t =
      arctan ((rexp (π * x) - Real.cos (π * u)) / Real.sin (π * u)) / π + 1 / 2 - u := by
  have hs := sin_pi_mul_pos hu
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_arctan_div_pi hs.ne' t)
    (integrable_stripPoissonKernel u).integrableOn (tendsto_arctan_div_pi_atBot hu)]
  ring

/-- The integral of the kernel over a right half-line: for `0 < u < 1`,
`∫_{t > x} P(u, t) dt = 1 / 2 - arctan ((exp (π x) - cos (π u)) / sin (π u)) / π`. -/
theorem integral_Ioi_stripPoissonKernel (hu : u ∈ Ioo 0 1) (x : ℝ) :
    ∫ t in Ioi x, stripPoissonKernel u t =
      1 / 2 - arctan ((rexp (π * x) - Real.cos (π * u)) / Real.sin (π * u)) / π := by
  have hs := sin_pi_mul_pos hu
  exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_arctan_div_pi hs.ne' t)
    (integrable_stripPoissonKernel u).integrableOn (tendsto_arctan_div_pi_atTop hs)

/-- **The left density has mass `1 - u`**: `∫ P(u, t) dt = 1 - u` for `0 < u < 1`. -/
theorem integral_stripPoissonKernel (hu : u ∈ Ioo 0 1) :
    ∫ t, stripPoissonKernel u t = 1 - u := by
  have hs := sin_pi_mul_pos hu
  rw [integral_of_hasDerivAt_of_tendsto (fun t ↦ hasDerivAt_arctan_div_pi hs.ne' t)
    (integrable_stripPoissonKernel u) (tendsto_arctan_div_pi_atBot hu)
    (tendsto_arctan_div_pi_atTop hs)]
  ring

/-- **The right density has mass `u`**: `∫ P(1 - u, t) dt = u` for `0 < u < 1`. -/
theorem integral_stripPoissonKernel_one_sub (hu : u ∈ Ioo 0 1) :
    ∫ t, stripPoissonKernel (1 - u) t = u := by
  rw [integral_stripPoissonKernel ⟨by linarith [hu.2], by linarith [hu.1]⟩, sub_sub_cancel]

/-! ### The kernel as a pullback of the Poisson kernel of the upper half-plane -/

/-- The common computation behind the two boundary lines: with `a = exp (-π t)` and
`b = exp (-π v)`, the half-plane kernel at the pole `b (c + i s)` and the boundary point `a`,
multiplied by `π a`, is `s / (2 (cosh (π (t - v)) - c))` whenever `s ^ 2 + c ^ 2 = 1`. -/
private theorem div_cosh_sub_eq (s c v t : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    s / (2 * (Real.cosh (π * (t - v)) - c)) =
      π * rexp (-(π * t)) * (rexp (-(π * v)) * s /
        (π * ((rexp (-(π * t)) - rexp (-(π * v)) * c) ^ 2 + (rexp (-(π * v)) * s) ^ 2))) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have e₁ : rexp (π * (t - v)) = rexp (π * t) / rexp (π * v) := by rw [mul_sub, Real.exp_sub]
  have e₂ : rexp (-(π * (t - v))) = rexp (π * v) / rexp (π * t) := by
    rw [show -(π * (t - v)) = π * v - π * t by ring, Real.exp_sub]
  rw [Real.cosh_eq, e₁, e₂, Real.exp_neg (π * t), Real.exp_neg (π * v)]
  have ha := Real.exp_pos (π * t)
  have hb := Real.exp_pos (π * v)
  generalize rexp (π * t) = a at ha ⊢
  generalize rexp (π * v) = b at hb ⊢
  have hc : c < 1 := by nlinarith [sq_pos_of_ne_zero hs]
  -- `positivity` and `field_simp` use these two facts from the context
  have := mul_pos (mul_pos ha hb) (sub_pos.2 hc)
  have h₂ : (a / b + b / a) / 2 - c = ((a - b) ^ 2 + 2 * (a * b * (1 - c))) / (2 * a * b) := by
    field_simp
    ring
  have : 0 < (a - b) ^ 2 + 2 * (a * b * (1 - c)) := by positivity
  rw [h₂]
  field_simp
  linear_combination a ^ 2 * hsc

/-- The pole `exp (π i z)` has real part `exp (-π im z) cos (π re z)`. -/
private theorem exp_pi_mul_I_re (z : ℂ) :
    (Complex.exp (π * Complex.I * z)).re = rexp (-(π * z.im)) * Real.cos (π * z.re) := by
  simp [Complex.exp_re]

/-- The pole `exp (π i z)` has imaginary part `exp (-π im z) sin (π re z)`. -/
private theorem exp_pi_mul_I_im (z : ℂ) :
    (Complex.exp (π * Complex.I * z)).im = rexp (-(π * z.im)) * Real.sin (π * z.re) := by
  simp [Complex.exp_im]

/-- **The left density is a pulled-back half-plane kernel.** The map `w ↦ exp (π i w)` sends
the line `re w = 0` to the positive half-axis, `i t ↦ exp (-π t)`, with derivative of size
`π exp (-π t)`. For every `z`, `P(re z, t - im z)` is the Poisson kernel of the upper half-plane at
the pole `exp (π i z)` and the boundary point `exp (-π t)`, times that derivative. -/
theorem stripPoissonKernel_eq_upperHalfPlanePoissonKernel (z : ℂ) (t : ℝ) :
    stripPoissonKernel z.re (t - z.im) = π * rexp (-(π * t)) *
      upperHalfPlanePoissonKernel (Complex.exp (π * Complex.I * z)) (rexp (-(π * t))) := by
  rw [upperHalfPlanePoissonKernel_eq, Complex.normSq_ofReal_sub, exp_pi_mul_I_re, exp_pi_mul_I_im,
    stripPoissonKernel_def]
  exact div_cosh_sub_eq _ _ _ _ (Real.sin_sq_add_cos_sq _)

/-- **The right density is a pulled-back half-plane kernel.** The map `w ↦ exp (π i w)` sends
the line `re w = 1` to the negative half-axis, `1 + i t ↦ -exp (-π t)`, with derivative of size
`π exp (-π t)`. For every `z`, `P(1 - re z, t - im z)` is the Poisson kernel of the upper
half-plane at the pole `exp (π i z)` and the boundary point `-exp (-π t)`, times that
derivative. -/
theorem stripPoissonKernel_one_sub_eq_upperHalfPlanePoissonKernel (z : ℂ) (t : ℝ) :
    stripPoissonKernel (1 - z.re) (t - z.im) = π * rexp (-(π * t)) *
      upperHalfPlanePoissonKernel (Complex.exp (π * Complex.I * z)) (-rexp (-(π * t))) := by
  rw [upperHalfPlanePoissonKernel_eq, Complex.normSq_ofReal_sub, exp_pi_mul_I_re, exp_pi_mul_I_im,
    stripPoissonKernel_one_sub, ← sub_neg_eq_add,
    div_cosh_sub_eq _ _ _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _)]
  ring

end TauCeti
