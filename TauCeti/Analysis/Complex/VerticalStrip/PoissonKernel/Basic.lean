/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Poisson kernel of the unit strip

For `0 < u < 1` and real `t` put

`P(u, t) = sin (π u) / (2 (cosh (π t) - cos (π u)))`

(`TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`). Seen from the point `z = u + i v` of
the strip `0 < re z < 1`, harmonic measure on the two boundary lines `re z = 0` and `re z = 1`
has the densities `t ↦ P(u, t - v)` and `t ↦ P(1 - u, t - v)` with respect to Lebesgue measure on
the imaginary coordinate `t`. These densities are the weights of the Poisson representation of
bounded holomorphic functions on the strip, and the integrals of the logarithms of the boundary
norms against them bound the complex interpolation norm.

This file proves the facts about the kernel used there: it is positive, even in `t`, and turns
into its mirror image `sin (π u) / (2 (cosh (π t) + cos (π u)))` under `u ↦ 1 - u`; it decays
like `exp (-π |t|)`, so that it lies in every `Lʳ(ℝ)`, `0 < r ≤ ∞`; and its total mass is `1 - u`.
In particular the two boundary lines receive the masses `1 - u` and `u`, which add up to `1`.

The mass comes from the explicit primitive `t ↦ arctan ((exp (π t) - cos (π u)) / sin (π u)) / π`,
whose limits at `-∞` and `+∞` are `u - 1 / 2` and `1 / 2`. Its derivative is the case `σ = 1` of
the substitution identity `TauCeti.Complex.HadamardThreeLines.mul_div_mul_one_add_sq_inv`, which
carries the Cauchy density `1 / (π (1 + x ^ 2))` to the kernel under
`x = (σ e - cos (π u)) / sin (π u)`.

## Main statements

* `TauCeti.Complex.HadamardThreeLines.stripPoissonKernel_pos`: positivity for `0 < u < 1`.
* `TauCeti.Complex.HadamardThreeLines.abs_stripPoissonKernel_le`: exponential decay.
* `TauCeti.Complex.HadamardThreeLines.memLp_stripPoissonKernel`: membership in every `Lʳ`.
* `TauCeti.Complex.HadamardThreeLines.integral_stripPoissonKernel`: the mass is `1 - u`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3, pp. 93–94.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.9.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal

namespace TauCeti.Complex.HadamardThreeLines

variable {u : ℝ}

/-- The Poisson kernel `P(u, t) = sin (π u) / (2 (cosh (π t) - cos (π u)))` of the strip
`0 < re z < 1`. For `0 < u < 1`, harmonic measure of the line `re z = 0` seen from `u + i v` has
density `t ↦ P(u, t - v)`, and that of the line `re z = 1` has density `t ↦ P(1 - u, t - v)`. -/
noncomputable def stripPoissonKernel (u t : ℝ) : ℝ :=
  sin (π * u) / (2 * (cosh (π * t) - cos (π * u)))

/-- The defining formula of `TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`. -/
theorem stripPoissonKernel_def (u t : ℝ) :
    stripPoissonKernel u t = sin (π * u) / (2 * (cosh (π * t) - cos (π * u))) := by
  rw [stripPoissonKernel]

/-- The strip Poisson kernel is even in the boundary coordinate. -/
@[simp]
theorem stripPoissonKernel_neg (u t : ℝ) : stripPoissonKernel u (-t) = stripPoissonKernel u t := by
  simp only [stripPoissonKernel_def, mul_neg, cosh_neg]

/-- The kernel of the line `re z = 1`, obtained by reflecting the strip about its middle line. -/
theorem stripPoissonKernel_one_sub (u t : ℝ) :
    stripPoissonKernel (1 - u) t = sin (π * u) / (2 * (cosh (π * t) + cos (π * u))) := by
  rw [stripPoissonKernel_def, mul_one_sub, sin_pi_sub, cos_pi_sub, sub_neg_eq_add]

/-- Reflecting `u` about `1` changes the sign of the kernel. -/
private theorem stripPoissonKernel_two_sub (u t : ℝ) :
    stripPoissonKernel (2 - u) t = -stripPoissonKernel u t := by
  rw [stripPoissonKernel_def, stripPoissonKernel_def, mul_sub, mul_comm π 2, sin_two_pi_sub,
    cos_two_pi_sub, neg_div]

/-- The kernel vanishes identically when `sin (π u) = 0`. -/
private theorem stripPoissonKernel_of_sin_eq_zero (hs : sin (π * u) = 0) (t : ℝ) :
    stripPoissonKernel u t = 0 := by
  rw [stripPoissonKernel_def, hs, zero_div]

/-- For `0 < u < 1` the strip Poisson kernel is positive. -/
theorem stripPoissonKernel_pos (hu : u ∈ Ioo 0 1) (t : ℝ) : 0 < stripPoissonKernel u t := by
  have hs := sin_pi_mul_pos_of_pos_of_lt_one hu.1 hu.2
  rw [stripPoissonKernel_def]
  exact div_pos hs (mul_pos two_pos (sub_pos.2 (cos_lt_cosh_of_sin_ne_zero hs.ne' _)))

/-- The strip Poisson kernel is continuous in the boundary coordinate, for every `u`. -/
@[fun_prop]
theorem continuous_stripPoissonKernel (u : ℝ) : Continuous (stripPoissonKernel u) := by
  by_cases hs : sin (π * u) = 0
  · simp only [funext (stripPoissonKernel_of_sin_eq_zero hs), continuous_const]
  rw [funext (stripPoissonKernel_def u)]
  exact continuous_const.div (by fun_prop) fun t ↦
    (mul_pos two_pos (sub_pos.2 (cos_lt_cosh_of_sin_ne_zero hs _))).ne'

/-- **Exponential decay of the strip Poisson kernel.** The constant is `0` when `sin (π u) = 0`,
where the kernel vanishes identically. -/
theorem abs_stripPoissonKernel_le (u t : ℝ) :
    |stripPoissonKernel u t| ≤ |sin (π * u)| / (1 - |cos (π * u)|) * exp (-(π * |t|)) := by
  by_cases hs : sin (π * u) = 0
  · simp [stripPoissonKernel_of_sin_eq_zero hs, hs]
  have hc := abs_cos_lt_one_of_sin_ne_zero hs
  have hden := cos_lt_cosh_of_sin_ne_zero hs (π * t)
  -- `2 cosh x ≥ exp |x|` and `cosh x ≥ 1` give `2 (cosh x - cos a) ≥ (1 - |cos a|) exp |x|`.
  have hcosh : exp (π * |t|) ≤ 2 * cosh (π * t) := by
    have h := exp_le_two_mul_cosh |π * t|
    rwa [cosh_abs, abs_mul, abs_of_pos pi_pos] at h
  have hlow : (1 - |cos (π * u)|) * exp (π * |t|) ≤ 2 * (cosh (π * t) - cos (π * u)) := by
    nlinarith [mul_nonneg (abs_nonneg (cos (π * u))) (sub_nonneg.2 (one_le_cosh (π * t))),
      mul_le_mul_of_nonneg_left hcosh (sub_nonneg.2 hc.le), le_abs_self (cos (π * u))]
  rw [stripPoissonKernel_def, abs_div, abs_of_pos (by linarith : 0 < 2 * (cosh (π * t) -
    cos (π * u))), exp_neg, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _)
    (mul_pos (sub_pos.2 hc) (exp_pos _)) hlow

/-- The strip Poisson kernel lies in every `Lʳ(ℝ)`, `0 < r ≤ ∞`. -/
theorem memLp_stripPoissonKernel (u : ℝ) {r : ℝ≥0∞} (hr : r ≠ 0) :
    MemLp (stripPoissonKernel u) r := by
  have hm := (continuous_stripPoissonKernel u).aestronglyMeasurable (μ := volume)
  refine ((memLp_exp_neg_mul_abs pi_pos r hr).const_mul
    (|sin (π * u)| / (1 - |cos (π * u)|))).of_le hm (.of_forall fun t ↦ ?_)
  rw [norm_eq_abs, norm_of_nonneg (mul_nonneg (div_nonneg (abs_nonneg _)
    (sub_nonneg.2 (abs_cos_le_one _))) (exp_pos _).le)]
  exact abs_stripPoissonKernel_le u t

/-- The strip Poisson kernel is integrable on the line, for every `u`. -/
theorem integrable_stripPoissonKernel (u : ℝ) : Integrable (stripPoissonKernel u) :=
  memLp_one_iff_integrable.1 (memLp_stripPoissonKernel u one_ne_zero)

/-- **The substitution identity behind the strip Poisson kernel.** With `c = cos (π u)`,
`s = sin (π u)`, `p = π`, `σ = ±1` and `e` either of `exp (π t)` and `exp (-π t)`, so that
`cosh (π t) = (e⁻¹ + e) / 2`, the substitution `x = (σ e - c) / s` carries the Cauchy density
`1 / (π (1 + x ^ 2))` to the kernel `s / (2 (cosh (π t) - σ c))`: both sides equal
`e s / (e ^ 2 + 1 - 2 σ e c)`. -/
theorem mul_div_mul_one_add_sq_inv {e s c σ p : ℝ} (he : e ≠ 0) (hp : p ≠ 0)
    (hσ : σ ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1) :
    p * e / s * (p * (1 + ((σ * e - c) / s) ^ 2))⁻¹ = s / (2 * ((e⁻¹ + e) / 2 - σ * c)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have h₁ : s ^ 2 + (σ * e - c) ^ 2 = e ^ 2 + 1 - 2 * σ * e * c := by
    linear_combination e ^ 2 * hσ + hsc
  have h₂ : 2 * ((e⁻¹ + e) / 2 - σ * c) = (e ^ 2 + 1 - 2 * σ * e * c) / e := by
    field_simp
    ring
  rw [h₂, div_pow, one_add_div (pow_ne_zero 2 hs), h₁]
  field_simp

/-- The primitive `arctan ((exp (π t) - cos (π u)) / sin (π u)) / π` of the kernel. -/
private theorem hasDerivAt_arctan_div_pi (t : ℝ) :
    HasDerivAt (fun t ↦ arctan ((exp (π * t) - cos (π * u)) / sin (π * u)) / π)
      (stripPoissonKernel u t) t := by
  have hd : HasDerivAt (fun t ↦ (exp (π * t) - cos (π * u)) / sin (π * u))
      (exp (π * t) * π / sin (π * u)) t := by
    simpa using (((hasDerivAt_id t).const_mul π).exp.sub_const (cos (π * u))).div_const
      (sin (π * u))
  convert hd.arctan.div_const π using 1
  -- The case `σ = 1`, `e = exp (π t)` of the substitution identity.
  have h := mul_div_mul_one_add_sq_inv (σ := 1) (exp_pos (π * t)).ne' pi_ne_zero (one_pow 2)
    (sin_sq_add_cos_sq (π * u))
  rw [mul_inv] at h
  rw [stripPoissonKernel_def, cosh_eq, exp_neg]
  linear_combination -h

/-- The mass of the kernel for `0 < u < 1`, from the primitive `arctan`. -/
private theorem integral_stripPoissonKernel_of_lt_one (hu : u ∈ Ioo 0 1) :
    ∫ t, stripPoissonKernel u t = 1 - u := by
  have hπu : π * u - π / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [pi_pos, hu.1, hu.2]
  have hs := sin_pi_mul_pos_of_pos_of_lt_one hu.1 hu.2
  have hexp : Tendsto (fun t ↦ exp (π * t)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot pi_pos)
  have hbot : Tendsto (fun t ↦ arctan ((exp (π * t) - cos (π * u)) / sin (π * u)) / π) atBot
      (𝓝 (arctan ((0 - cos (π * u)) / sin (π * u)) / π)) :=
    (((continuous_arctan.tendsto _).comp ((hexp.sub_const _).div_const _)).div_const _)
  have htop : Tendsto (fun t ↦ arctan ((exp (π * t) - cos (π * u)) / sin (π * u)) / π) atTop
      (𝓝 (π / 2 / π)) :=
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atTop_add_const_right _ _ (tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop pi_pos))).atTop_div_const hs)).div_const _
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_arctan_div_pi
    (integrable_stripPoissonKernel u) hbot htop]
  -- `-cos a / sin a = tan (a - π / 2)`, so the limit at `-∞` is `(π u - π / 2) / π`.
  rw [zero_sub, ← sin_sub_pi_div_two, ← cos_sub_pi_div_two (π * u), ← tan_eq_sin_div_cos,
    arctan_tan hπu.1 hπu.2]
  field_simp
  ring

/-- **Mass of the strip Poisson kernel.** For `0 < u < 2` the kernel has total mass `1 - u`; for
`0 < u < 1` this is the harmonic measure `1 - u` of the line `re z = 0` seen from `u`. -/
theorem integral_stripPoissonKernel (hu : u ∈ Ioo 0 2) : ∫ t, stripPoissonKernel u t = 1 - u := by
  rcases lt_trichotomy u 1 with h | rfl | h
  · exact integral_stripPoissonKernel_of_lt_one ⟨hu.1, h⟩
  · simp [funext (stripPoissonKernel_of_sin_eq_zero (u := 1) (by simp))]
  · have h' := integral_stripPoissonKernel_of_lt_one (u := 2 - u) ⟨by linarith [hu.2], by linarith⟩
    simp only [stripPoissonKernel_two_sub, integral_neg] at h'
    linarith

end TauCeti.Complex.HadamardThreeLines
