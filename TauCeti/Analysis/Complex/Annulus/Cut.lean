/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Cauchy's theorem on an annulus cut along the negative real axis

Let `0 < ε ≤ r`, let `F` be continuous on the closed annulus `ε ≤ |z| ≤ r` and holomorphic on the
open annulus `ε < |z| < r`, with values in a complex normed space, and let `s ∈ ℂ`. The function
`z ↦ z ^ s F(z)`, with the principal branch of the power, is holomorphic on the open annulus cut
along the negative real axis, and jumps across the cut: at `-t`, `t > 0`, its boundary values from
above and below are `e^{± i π s} t ^ s F(-t)`. Cauchy's theorem on the cut annulus therefore
relates its integrals over the two boundary circles to the integral of the jump along the cut:

`∮_{|z| = r} z ^ s F(z) dz - ∮_{|z| = ε} z ^ s F(z) dz = -2 i sin (π s) ∫_ε^r t ^ s F(-t) dt`

(`TauCeti.Complex.circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul`). Under `z = e^w` the cut
annulus is the image of the rectangle `[log ε, log r] × [-π, π]`, on which
`w ↦ e^{(1 + s) w} F(e^w)` is continuous and holomorphic in the interior, so the identity is the
Cauchy–Goursat theorem for this rectangle
(`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`): its vertical sides
give the two circle integrals and its horizontal sides the two edges of the cut.

This is the identity behind Seeley's contour integral `(i / 2π) ∫_Γ λ ^ s (A - λ)⁻¹ dλ` for the
complex powers of a positive operator `A`: the contour `Γ` runs in along the upper edge of the cut,
around a circle of radius `r` and out along the lower edge, and the identity shows that the
integral does not depend on `r` and collapses onto the cut as `r → 0`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

open Complex Set Metric MeasureTheory intervalIntegral
open scoped Real Interval

namespace TauCeti.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The circle integral of `z ^ s F(z)` over `|z| = ρ` is `i ∫_{-π}^{π} g(log ρ + i y) dy` for
`g(w) = e^{(1 + s) w} F(e^w)`: on `(-π, π]` the principal power of `ρ e^{i y}` is
`e^{s (log ρ + i y)}`. -/
private theorem circleIntegral_cpow_smul_eq {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ) (F : ℂ → E) :
    (∮ z in C(0, ρ), z ^ s • F z) =
      I • ∫ y in -π..π, exp ((1 + s) * (Real.log ρ + y * I)) • F (exp (Real.log ρ + y * I)) := by
  rw [← TauCeti.integral_neg_pi_pi_eq_circleIntegral, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
  have hc : circleMap 0 ρ y = exp (Real.log ρ + y * I) := by
    rw [circleMap_zero, exp_add, ← ofReal_exp, Real.exp_log hρ]
  have hlog : log (exp (Real.log ρ + y * I)) = Real.log ρ + y * I :=
    log_exp (by simpa using hy.1) (by simpa using hy.2)
  rw [hc, cpow_def_of_ne_zero (exp_ne_zero _), hlog, smul_smul, smul_smul]
  congr 1
  rw [show ∀ w : ℂ, exp ((1 + s) * w) = exp w * exp (w * s) from fun w ↦ by
    rw [← exp_add]; ring_nf]
  ring

/-- Along a horizontal side `Im w = c` of the rectangle with `e^{i c} = -1`, the function
`w ↦ e^{(1 + s) w} F(e^w)` is `-e^{i c s} e^x ((e^x) ^ s F(-e^x))` at `w = x + i c`. -/
private theorem exp_smul_eq_of_exp_mul_I_eq_neg_one {c : ℝ} (hc : exp (c * I) = -1) (s : ℂ)
    (F : ℂ → E) (x : ℝ) :
    exp ((1 + s) * (x + c * I)) • F (exp (x + c * I)) =
      (-exp (c * I * s)) • (Real.exp x • (((Real.exp x : ℝ) : ℂ) ^ s • F (-(Real.exp x : ℝ)))) := by
  have hx : exp (x + c * I) = -((Real.exp x : ℝ) : ℂ) := by
    rw [exp_add, hc, ofReal_exp]
    ring
  have hpow : ((Real.exp x : ℝ) : ℂ) ^ s = exp (x * s) := by
    rw [ofReal_exp, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp [Real.pi_pos])
      (by simp [Real.pi_pos.le])]
  rw [hx, hpow, ← Complex.coe_smul, smul_smul, smul_smul, ofReal_exp]
  congr 1
  have : exp ((1 + s) * (x + c * I)) = exp (c * I) * exp (c * I * s) * exp x * exp (x * s) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    ring_nf
  rw [this, hc]
  ring

/-- `exp` maps the rectangle `[log ε, log r] × [-π, π]` into the closed annulus `ε ≤ |z| ≤ r`, and
the interior of the rectangle into the open annulus `ε < |z| < r`. -/
private theorem mapsTo_exp_reProdIm {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    MapsTo exp ([[Real.log ε, Real.log r]] ×ℂ [[-π, π]]) (closedBall 0 r \ ball 0 ε) ∧
      MapsTo exp (Ioo (min (Real.log ε) (Real.log r)) (max (Real.log ε) (Real.log r)) ×ℂ
        Ioo (min (-π) π) (max (-π) π)) (ball 0 r \ closedBall 0 ε) := by
  have hr : 0 < r := hε.trans_le hεr
  have hlog := Real.log_le_log hε hεr
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hw := hw.1
    rw [mem_preimage, uIcc_of_le hlog] at hw
    rw [closedBall_diff_ball_eq_preimage, mem_preimage, norm_exp, mem_Icc]
    exact ⟨by simpa [Real.exp_log hε] using Real.exp_le_exp.2 hw.1,
      by simpa [Real.exp_log hr] using Real.exp_le_exp.2 hw.2⟩
  · have hw := hw.1
    rw [mem_preimage, min_eq_left hlog, max_eq_right hlog] at hw
    rw [ball_diff_closedBall_eq_preimage, mem_preimage, norm_exp, mem_Ioo]
    exact ⟨by simpa [Real.exp_log hε] using Real.exp_lt_exp.2 hw.1,
      by simpa [Real.exp_log hr] using Real.exp_lt_exp.2 hw.2⟩

/-- **Cauchy's theorem on the cut annulus.** Let `0 < ε ≤ r` and let `F` be continuous on the
closed annulus `ε ≤ |z| ≤ r` and holomorphic on the open annulus `ε < |z| < r`. For every `s ∈ ℂ`,
with the principal branch of `z ^ s`,

`∮_{|z| = r} z ^ s F(z) dz - ∮_{|z| = ε} z ^ s F(z) dz = -2 i sin (π s) ∫_ε^r t ^ s F(-t) dt`.

The right side is minus the integral over `t ∈ [ε, r]` of the jump
`(e^{i π s} - e^{-i π s}) t ^ s F(-t)` between the boundary values of `z ^ s F(z)` at `-t` from
above and from below. -/
theorem circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul {F : ℂ → E}
    {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (hFc : ContinuousOn F (closedBall 0 r \ ball 0 ε))
    (hFd : DifferentiableOn ℂ F (ball 0 r \ closedBall 0 ε)) (s : ℂ) :
    (∮ z in C(0, r), z ^ s • F z) - (∮ z in C(0, ε), z ^ s • F z) =
      (-2 * I * sin (π * s)) • ∫ t in ε..r, (t : ℂ) ^ s • F (-t) := by
  have hr : 0 < r := hε.trans_le hεr
  set g : ℂ → E := fun w ↦ exp ((1 + s) * w) • F (exp w) with hg
  -- `g` is continuous on the rectangle `[log ε, log r] × [-π, π]` and holomorphic on its
  -- interior, since `exp` maps them into the closed and the open annulus.
  have hmaps := mapsTo_exp_reProdIm hε hεr
  have hexp : Differentiable ℂ fun w : ℂ ↦ exp ((1 + s) * w) :=
    differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
    ⟨Real.log ε, -π⟩ ⟨Real.log r, π⟩
    (hexp.continuous.continuousOn.smul (hFc.comp continuous_exp.continuousOn hmaps.1))
    (hexp.differentiableOn.smul (hFd.comp differentiable_exp.differentiableOn hmaps.2))
  simp only [hg] at hrect
  -- The vertical sides are the two circle integrals.
  rw [← circleIntegral_cpow_smul_eq hr, ← circleIntegral_cpow_smul_eq hε] at hrect
  -- The horizontal sides are the edges of the cut, after the substitution `t = e^x`.
  have hside {c : ℝ} (hc : exp (c * I) = -1) :
      (∫ x in Real.log ε..Real.log r, exp ((1 + s) * (x + c * I)) • F (exp (x + c * I))) =
        (-exp (c * I * s)) • ∫ t in ε..r, (t : ℂ) ^ s • F (-t) := by
    simp_rw [exp_smul_eq_of_exp_mul_I_eq_neg_one hc s F, intervalIntegral.integral_smul]
    congr 1
    have := integral_deriv_smul_comp_of_deriv_nonneg (g := fun t : ℝ ↦ (t : ℂ) ^ s • F (-t))
      (f := Real.exp) (f' := Real.exp) (a := Real.log ε) (b := Real.log r)
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
      (fun x _ ↦ (Real.exp_pos x).le)
    rwa [Real.exp_log hε, Real.exp_log hr] at this
  have hπ : exp ((π : ℝ) * I) = -1 := by simp
  have hnπ : exp ((-π : ℝ) * I) = -1 := by simp
  rw [hside hnπ, hside hπ] at hrect
  -- What remains is `e^{-i π s} - e^{i π s} = -2 i sin (π s)`.
  have hsin : -exp ((π : ℝ) * I * s) - -exp ((-π : ℝ) * I * s) = -2 * I * sin (π * s) := by
    rw [sin, show ((-π : ℝ) : ℂ) * I * s = -(π * s) * I by push_cast; ring,
      show (π : ℂ) * I * s = π * s * I by ring]
    linear_combination (exp (-(π * s) * I) - exp (π * s * I)) * I_sq
  rw [← hsin, sub_smul]
  linear_combination (norm := module) hrect

end TauCeti.Complex
