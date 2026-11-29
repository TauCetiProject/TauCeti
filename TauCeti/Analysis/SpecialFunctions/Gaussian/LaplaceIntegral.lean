/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay

/-!
# Half-line Gaussian–Laplace integrals

This file develops vertical-strip norm bounds, positive scaling, and complex differentiation with
respect to both the Laplace parameter `z` and the Mellin exponent `s` for half-line integrals of
the form

  `∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)`

with complex quadratic rate `b : ℂ` (`0 < b.re`), Mellin exponent `s : ℂ`, and linear Laplace
parameter `z : ℂ`. Completing the square on `-b.re u² - z.re u` absorbs the linear term into half
the Gaussian weight, so the integral converges on `(0, ∞)` whenever `0 < b.re` and `0 < s.re` for
every `z : ℂ`, is an entire function of `z` whose derivative multiplies the integrand by `-u` (via
`TauCeti.hasDerivAt_integral_cpow_mul_cexp_mul_sub_mul_pow_Ioi` in
`TauCeti.MeasureTheory.Integral.Exp.PowerDecay` specialized to degree `2`), and defines a
holomorphic function of `s` on the open right half-plane `{s : ℂ | 0 < s.re}` whose derivative
inserts `Complex.log u` into the integrand. See
`TauCeti.integrableOn_cpow_mul_cexp_mul_sub_mul_pow_Ioi` and
`TauCeti.integrableOn_cpow_mul_cexp_mul_sub_mul_pow_Ioi_of_pos` in
`TauCeti.MeasureTheory.Integral.Exp.Decay` for `(0, ∞)` and `(a, ∞)` integrability (and
`TauCeti.integrableOn_rpow_mul_exp_mul_sub_mul_pow_Ioi_of_pos` / `_of_nonneg` for real majorants).

The Gaussian–Laplace integral itself is entire in `z` (for `0 < b.re` and `0 < s.re`), and at
`b = 1 / 2` and `s = a + 1 / 2` it is the half-line Laplace kernel of Weber's parabolic cylinder
function `U(a, z)` (DLMF 12.5.1), providing the termwise shifted integrals, vertical-strip bounds,
and Mellin-parameter holomorphy used in `TauCeti.Analysis.SpecialFunctions.Hermite.Laplace.Series`
for the Laplace–Hermite rotational series under its convergence hypotheses (`‖r‖ < 1`, or
`‖r‖ ≤ 1` with `0 < x.re`, or `‖r‖ ≤ 1` with `0 ≤ x.re` and `s.re < 0`).

## Main results

* `TauCeti.norm_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_le_add`: vertical-strip norm bound
  on `σ₁ ≤ s.re ≤ σ₂` (`0 < σ₁`) by the sum of the two real endpoint integrals.
* `TauCeti.integral_cpow_mul_cexp_neg_mul_sq_mul_sq_sub_mul_Ioi_eq_cpow_mul_integral`: positive
  scaling `v = c u` (`0 < c`) pulls out `(c : ℂ) ^ (-s)` and replaces `(b c², z)` by `(b, z / c)`.
* `TauCeti.hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`,
  `TauCeti.differentiable_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`: complex derivative and
  entireness in `z` for `0 < b.re` and `0 < s.re`.
* `TauCeti.hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_left`,
  `TauCeti.differentiableOn_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`: derivative and
  holomorphy in `s` on `{s : ℂ | 0 < s.re}` for `0 < b.re` and any `z : ℂ`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i).
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- On `(0, ∞)`, `u ↦ u ^ s * exp (-b u² - c u)` is integrable whenever `0 < b` and `-1 < s`. -/
private theorem integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi {b s : ℝ} (hb : 0 < b)
    (hs : -1 < s) (c : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ s * rexp (-b * u ^ 2 - c * u)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_mul_sub_mul_pow (n := 2) (by norm_num) hs hb (-c)).congr_fun
    (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  ring_nf

private theorem re_neg_mul_sq_sub_mul (b z : ℂ) (u : ℝ) :
    (-b * (u : ℂ) ^ 2 - z * u).re = -b.re * u ^ 2 - z.re * u := by
  simp [sq]

/-- For `0 < u` and any `b s z : ℂ`, the norm of
`(u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)` is
`u ^ s.re * exp (-b.re * u ^ 2 - z.re * u)`. -/
private theorem norm_cpow_mul_cexp_neg_mul_sq_sub_mul (b s z : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)‖ =
      u ^ s.re * rexp (-b.re * u ^ 2 - z.re * u) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp, re_neg_mul_sq_sub_mul]

/-- On any vertical strip `σ₁ ≤ s.re ≤ σ₂` (`0 < σ₁`, `0 < b.re`), the norm of the complex
Gaussian–Laplace integral is bounded by the sum of the two real endpoint integrals at `σ₁` and
`σ₂`. -/
theorem norm_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_le_add {b s : ℂ} {σ₁ σ₂ : ℝ}
    (hb : 0 < b.re) (hσ₁ : 0 < σ₁) (hlo : σ₁ ≤ s.re) (hhi : s.re ≤ σ₂) (z : ℂ) :
    ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)‖ ≤
      (∫ u in Ioi (0 : ℝ), u ^ (σ₁ - 1) * rexp (-b.re * u ^ 2 - z.re * u)) +
        ∫ u in Ioi (0 : ℝ), u ^ (σ₂ - 1) * rexp (-b.re * u ^ 2 - z.re * u) := by
  have hint₁ := integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb (by linarith : -1 < σ₁ - 1) z.re
  have hint₂ := integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb
    (by linarith : -1 < σ₂ - 1) z.re
  rw [← integral_add hint₁ hint₂]
  refine norm_integral_le_of_norm_le (hint₁.add hint₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_cpow_mul_cexp_neg_mul_sq_sub_mul b (s - 1) z hu, Complex.sub_re, Complex.one_re,
    ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_add_rpow_of_mem_Icc hu ⟨by linarith, by linarith⟩) (Real.exp_pos _).le

/-- Positive rescaling `v = c * u` (`0 < c`) in the half-line Gaussian–Laplace integral: for every
`b s z : ℂ`, `∫_{u > 0} u^{s - 1} exp (-(b c²) u² - z u) du` equals
`c^{-s} ∫_{v > 0} v^{s - 1} exp (-b v² - (z / c) v) dv`. -/
theorem integral_cpow_mul_cexp_neg_mul_sq_mul_sq_sub_mul_Ioi_eq_cpow_mul_integral {c : ℝ}
    (hc : 0 < c) (b s z : ℂ) :
    (∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (s - 1) * cexp (-(b * (c : ℂ) ^ 2) * (u : ℂ) ^ 2 - z * u)) =
      (c : ℂ) ^ (-s) * ∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) * cexp (-b * (v : ℂ) ^ 2 - (z / c) * v) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hm := mellin_comp_mul_left
    (fun v : ℝ => cexp (-b * (v : ℂ) ^ 2 - (z / c) * v)) s hc
  simp only [mellin, smul_eq_mul] at hm
  rw [← hm]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  congr 2
  push_cast
  field_simp

/-- For `0 < b.re` and `0 < s.re`, the Gaussian–Laplace integral
`w ↦ ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)` has complex
derivative `-∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)` at every
`z : ℂ`. -/
theorem hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b s : ℂ} (hb : 0 < b.re)
    (hs : 0 < s.re) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u))
      (-∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)) z := by
  have h := (hasDerivAt_integral_cpow_mul_cexp_mul_sub_mul_pow_Ioi (n := 2) (b := b) (s := s - 1)
    (by norm_num) hb (by simpa using hs) (-z)).comp z (hasDerivAt_neg z)
  have hF (s' w : ℂ) :
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s' * cexp ((-w) * u - b * (u : ℂ) ^ 2) =
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s' * cexp (-b * (u : ℂ) ^ 2 - w * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring_nf
  rw [sub_add_cancel, mul_neg_one] at h
  simpa only [Function.comp_def, hF] using h

/-- For `0 < b.re` and `0 < s.re`, the Gaussian–Laplace integral
`z ↦ ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)` is an entire
function on `ℂ`. -/
theorem differentiable_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b s : ℂ} (hb : 0 < b.re)
    (hs : 0 < s.re) :
    Differentiable ℂ fun z : ℂ =>
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u) :=
  fun z => (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs z).differentiableAt

/-- For `0 < b.re`, `0 < s₀.re`, and any `z : ℂ`, differentiating the Gaussian–Laplace integral
with respect to the Mellin exponent `s` at `s₀` inserts a factor `Complex.log u` into the
integrand. -/
theorem hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_left {b s₀ : ℂ} (hb : 0 < b.re)
    (hs₀ : 0 < s₀.re) (z : ℂ) :
    HasDerivAt
      (fun s : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u))
      (∫ u in Ioi (0 : ℝ),
        Complex.log u * (u : ℂ) ^ (s₀ - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)) s₀ := by
  let f : ℝ → ℂ := fun u => cexp (-b * (u : ℂ) ^ 2 - z * u)
  have hf_cont : Continuous f := by fun_prop
  have hf_loc : LocallyIntegrableOn f (Ioi 0) :=
    hf_cont.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hf_top : f =O[atTop] fun u : ℝ => rexp (-(b.re / 2) * u) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨rexp (z.re ^ 2 / (2 * b.re)), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u (hu : 1 ≤ u)
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    dsimp only [f]
    rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, re_neg_mul_sq_sub_mul]
    refine (exp_neg_mul_sq_sub_mul_le hb z.re u).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
  have hf_rpow : f =O[atTop] fun u : ℝ => u ^ (-(s₀.re + 1)) :=
    hf_top.trans (isLittleO_exp_neg_mul_rpow_atTop (half_pos hb) _).isBigO
  have hf_bot : f =O[𝓝[>] 0] fun u : ℝ => u ^ (-(0 : ℝ)) := by
    simp_rw [neg_zero, Real.rpow_zero]
    exact Asymptotics.isBigO_const_of_tendsto hf_cont.continuousWithinAt one_ne_zero
  have hm := (mellin_hasDerivAt_of_isBigO_rpow hf_loc hf_rpow (lt_add_one s₀.re) hf_bot hs₀).2
  simp only [mellin, smul_eq_mul] at hm
  refine hm.congr_deriv (setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_)
  rw [Complex.real_smul, Complex.ofReal_log hu.le]
  ring

/-- For `0 < b.re` and any `z : ℂ`, the Mellin parameter map
`s ↦ ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)` is holomorphic
on the open right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b : ℂ} (hb : 0 < b.re)
    (z : ℂ) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u))
      {s : ℂ | 0 < s.re} :=
  fun _ hs =>
    (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_left hb hs z).differentiableAt
      |>.differentiableWithinAt

end TauCeti
