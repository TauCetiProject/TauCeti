/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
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

(`TauCeti.Complex.circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul`), where
`-2 i sin (π s) = e^{-i π s} - e^{i π s}` (`TauCeti.Complex.neg_two_mul_I_mul_sin_pi_mul`). Under
`z = e^w` the cut annulus is the image of the rectangle `[log ε, log r] × [-π, π]`, on which
`w ↦ e^{(1 + s) w} F(e^w)` is continuous and holomorphic in the interior, so the identity is the
Cauchy–Goursat theorem for this rectangle
(`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`): its vertical sides
give the two circle integrals and its horizontal sides the two edges of the cut.

If `F` is continuous on the closed disc `|z| ≤ r` and holomorphic on the punctured open disc, and
`Re s > -1`, then both terms at radius `ε` are `O(ε ^ (1 + Re s))`, and letting `ε → 0` collapses
the circle integral onto the cut:

`∮_{|z| = r} z ^ s F(z) dz = -2 i sin (π s) ∫_0^r t ^ s F(-t) dt`

(`TauCeti.Complex.circleIntegral_cpow_smul_eq_smul_intervalIntegral`).

This is the identity behind Seeley's contour integral `(i / 2π) ∫_Γ λ ^ s (A - λ)⁻¹ dλ` for the
complex powers of a positive operator `A`: the contour `Γ` runs in along the upper edge of the cut,
around a circle of radius `r` and out along the lower edge, and the identity shows that the
integral does not depend on `r` and collapses onto the cut as `r → 0`.

The coordinate `z = e^w` on a single circle is
`TauCeti.Complex.circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp`. Integration by parts in it
gives, for `F` with continuous derivative `F'` on the circle, the boundary term at the cut:

`∮_{|z| = r} z ^ s F'(z) dz + s ∮_{|z| = r} z ^ (s - 1) F(z) dz = 2 i sin (π s) r ^ s F(-r)`

(`TauCeti.Complex.circleIntegral_cpow_smul_deriv_add`).

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

open Complex Set Metric MeasureTheory intervalIntegral Filter Topology
open scoped Real Interval

namespace TauCeti.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The factor `-2 i sin (π s)` of the jump of `z ^ s` across the cut is the difference
`e^{-i π s} - e^{i π s}` of the phases of the power below and above the cut. -/
theorem neg_two_mul_I_mul_sin_pi_mul (s : ℂ) :
    -2 * I * sin (π * s) = exp (-(π * s * I)) - exp (π * s * I) := by
  rw [← neg_mul]
  linear_combination -I * two_sin (π * s) - (exp (-(π * s) * I) - exp (π * s * I)) * I_sq

/-- The circle integral of `z ^ s F(z)` over `|z| = ρ` is `i ∫_{-π}^{π} g(log ρ + i y) dy` for
`g(w) = e^{(1 + s) w} F(e^w)`: on `(-π, π]` the principal power of `ρ e^{i y}` is
`e^{s (log ρ + i y)}`. When `F` is continuous on `|z| = ρ`, the integrand on the right is continuous
in `y ∈ ℝ` (`TauCeti.Complex.continuous_exp_mul_smul_comp_exp`), unlike the principal power on the
left, which jumps at the cut. -/
theorem circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp {ρ : ℝ} (hρ : 0 < ρ)
    (s : ℂ) (F : ℂ → E) :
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

/-- If `F` is continuous on the circle `|z| = ρ`, then for every `c` the function
`e^{c w} F(e^w)` is continuous along `w = log ρ + i y`, `y ∈ ℝ`. For `c = 1 + s` it is the integrand
on the right of `TauCeti.Complex.circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp`. -/
theorem continuous_exp_mul_smul_comp_exp {ρ : ℝ} (hρ : 0 < ρ) (c : ℂ) {F : ℂ → E}
    (hF : ContinuousOn F (sphere 0 ρ)) :
    Continuous fun y : ℝ ↦ exp (c * (Real.log ρ + y * I)) • F (exp (Real.log ρ + y * I)) := by
  refine Continuous.smul (by fun_prop) (hF.comp_continuous (by fun_prop) fun y ↦ ?_)
  simp [norm_exp, Real.exp_log hρ]

/-- **Integration by parts on the circle for a principal power.** Let `F` have derivative `F'` at
every point of the circle `|z| = r`, `r > 0`, with `F'` continuous on the circle. Then, with the
principal branch of the powers,

`∮_{|z| = r} z ^ s F'(z) dz + s ∮_{|z| = r} z ^ (s - 1) F(z) dz = 2 i sin (π s) r ^ s F(-r)`.

The right side is the jump of `z ^ s F(z)` across the cut at `-r`: its boundary value from above
minus that from below. -/
theorem circleIntegral_cpow_smul_deriv_add [CompleteSpace E] {r : ℝ} (hr : 0 < r) (s : ℂ)
    {F F' : ℂ → E} (hF : ∀ z ∈ sphere (0 : ℂ) r, HasDerivAt F (F' z) z)
    (hF' : ContinuousOn F' (sphere 0 r)) :
    (∮ z in C(0, r), z ^ s • F' z) + s • (∮ z in C(0, r), z ^ (s - 1) • F z) =
      (2 * I * sin (π * s)) • ((r : ℂ) ^ s • F (-r)) := by
  have hexp : exp (Real.log r) = r := by rw [← ofReal_exp, Real.exp_log hr]
  have hpow : (r : ℂ) ^ s = exp (Real.log r * s) := by rw [← ofReal_exp_cpow, Real.exp_log hr]
  have hFc : ContinuousOn F (sphere 0 r) := fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt
  have hd (y : ℝ) : HasDerivAt
      (fun y : ℝ ↦ exp (s * (Real.log r + y * I)) • F (exp (Real.log r + y * I)))
      (I • (exp ((1 + s) * (Real.log r + y * I)) • F' (exp (Real.log r + y * I))) +
        (s * I) • (exp ((1 + (s - 1)) * (Real.log r + y * I)) • F (exp (Real.log r + y * I))))
      y := by
    have hw : HasDerivAt (fun y : ℝ ↦ (Real.log r : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (Real.log r : ℂ)
    have hmem : exp (Real.log r + y * I) ∈ sphere (0 : ℂ) r := by
      simp [norm_exp, Real.exp_log hr]
    refine ((hw.const_mul s).cexp.smul ((hF _ hmem).scomp y hw.cexp)).congr_deriv ?_
    rw [show (1 + s) * (Real.log r + y * I) = s * (Real.log r + y * I) + (Real.log r + y * I) by
      ring, exp_add (s * _), add_sub_cancel]
    simp only [Function.comp_apply]
    module
  have hi₁ := ((continuous_exp_mul_smul_comp_exp hr (1 + s) hF').fun_const_smul
    I).intervalIntegrable (μ := volume) (-π) π
  have hi₂ := ((continuous_exp_mul_smul_comp_exp hr (1 + (s - 1)) hFc).fun_const_smul
    (s * I)).intervalIntegrable (μ := volume) (-π) π
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    (hi₁.add hi₂)
  rw [intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, mul_smul,
    ← circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hr,
    ← circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hr] at hftc
  have hend {c : ℝ} (hc : exp (c * I) = -1) :
      exp (s * (Real.log r + c * I)) • F (exp (Real.log r + c * I)) =
        exp (c * s * I) • ((r : ℂ) ^ s • F (-r)) := by
    rw [exp_add, hexp, hc, mul_neg_one, smul_smul, hpow, ← exp_add]
    ring_nf
  rw [hend (by simp), hend (c := -π) (by simp)] at hftc
  rw [hftc, ← sub_smul]
  congr 1
  rw [ofReal_neg, neg_mul, neg_mul]
  linear_combination neg_two_mul_I_mul_sin_pi_mul s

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
  have hlog := Real.log_le_log hε hεr
  have hmc : MapsTo exp ([[Real.log ε, Real.log r]] ×ℂ [[-π, π]]) (closedBall 0 r \ ball 0 ε) := by
    rw [uIcc_of_le hlog]
    exact mapsTo_exp_reProdIm_closedBall_diff_ball hε hr _
  have hmo : MapsTo exp (Ioo (min (Real.log ε) (Real.log r)) (max (Real.log ε) (Real.log r)) ×ℂ
      Ioo (min (-π) π) (max (-π) π)) (ball 0 r \ closedBall 0 ε) := by
    rw [min_eq_left hlog, max_eq_right hlog]
    exact mapsTo_exp_reProdIm_ball_diff_closedBall hε hr _
  have hexp : Differentiable ℂ fun w : ℂ ↦ exp ((1 + s) * w) :=
    differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
    ⟨Real.log ε, -π⟩ ⟨Real.log r, π⟩
    (hexp.continuous.continuousOn.smul (hFc.comp continuous_exp.continuousOn hmc))
    (hexp.differentiableOn.smul (hFd.comp differentiable_exp.differentiableOn hmo))
  simp only [hg] at hrect
  -- The vertical sides are the two circle integrals.
  rw [← circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hr,
    ← circleIntegral_cpow_smul_eq_smul_intervalIntegral_exp hε] at hrect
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
    rw [neg_two_mul_I_mul_sin_pi_mul, ofReal_neg]
    ring_nf
  rw [← hsin, sub_smul]
  linear_combination (norm := module) hrect

/-- If `‖F‖ ≤ C` on the closed disc `|z| ≤ ε` and `-1 < Re s`, then the circle integral of
`z ^ s F(z)` over `|z| = ε` and the integral of `t ^ s F(-t)` over `[0, ε]` are both
`O(ε ^ (1 + Re s))`, since `‖z ^ s‖ ≤ ε ^ Re s e^{π |Im s|}` on the circle. -/
private theorem norm_circleIntegral_cpow_smul_sub_smul_intervalIntegral_le {F : ℂ → E} {C ε : ℝ}
    (hε : 0 < ε) (hC : ∀ z ∈ closedBall (0 : ℂ) ε, ‖F z‖ ≤ C) {s : ℂ} (hs : -1 < s.re) (k : ℂ) :
    ‖(∮ z in C(0, ε), z ^ s • F z) - k • ∫ t in 0..ε, (t : ℂ) ^ s • F (-t)‖ ≤
      (2 * π * Real.exp (π * |s.im|) * C + ‖k‖ * C / (1 + s.re)) * ε ^ (1 + s.re) := by
  have hcirc : ‖∮ z in C(0, ε), z ^ s • F z‖ ≤
      2 * π * ε * (ε ^ s.re * Real.exp (π * |s.im|) * C) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hε.le fun z hz ↦ ?_
    have hz' : ‖z‖ = ε := mem_sphere_zero_iff_norm.1 hz
    have hpow : ‖z ^ s‖ ≤ ε ^ s.re * Real.exp (π * |s.im|) := hz' ▸ norm_cpow_le_mul_exp z s
    rw [norm_smul]
    exact mul_le_mul hpow (hC z (mem_closedBall_zero_iff.2 hz'.le)) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le)
  have hray : ‖∫ t in 0..ε, (t : ℂ) ^ s • F (-t)‖ ≤ C * (ε ^ (1 + s.re) / (1 + s.re)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t ↦ C * t ^ s.re) hε.le
      (Eventually.of_forall fun t ht ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow' hs).const_mul C)).trans_eq ?_
    · rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _ (by simpa [abs_of_pos ht.1] using ht.2))
        (Real.rpow_nonneg ht.1.le _)
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hs),
        Real.zero_rpow (by linarith), sub_zero, add_comm]
  have hε1 : ε * ε ^ s.re = ε ^ (1 + s.re) := by
    rw [Real.rpow_add hε, Real.rpow_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  calc _ ≤ 2 * π * ε * (ε ^ s.re * Real.exp (π * |s.im|) * C) +
        ‖k‖ * (C * (ε ^ (1 + s.re) / (1 + s.re))) := by gcongr
    _ = _ := by
      rw [← hε1]
      field_simp

/-- **The circle integral collapsed onto the cut.** Let `0 ≤ r`, let `F` be continuous on the
closed disc `|z| ≤ r` and holomorphic on the punctured open disc, and let `-1 < Re s`. Then, with
the principal branch of `z ^ s`,

`∮_{|z| = r} z ^ s F(z) dz = -2 i sin (π s) ∫_0^r t ^ s F(-t) dt`.

This is the limit `ε → 0` of
`TauCeti.Complex.circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul`: the circle integral over
`|z| = ε` is `O(ε ^ (1 + Re s))`, and so is the part of the cut integral over `[0, ε]`. -/
theorem circleIntegral_cpow_smul_eq_smul_intervalIntegral {F : ℂ → E} {r : ℝ} (hr : 0 ≤ r)
    (hFc : ContinuousOn F (closedBall 0 r)) (hFd : DifferentiableOn ℂ F (ball 0 r \ {0}))
    {s : ℂ} (hs : -1 < s.re) :
    (∮ z in C(0, r), z ^ s • F z) = (-2 * I * sin (π * s)) • ∫ t in 0..r, (t : ℂ) ^ s • F (-t) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  set k : ℂ := -2 * I * sin (π * s)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hFc
  have hint {a b : ℝ} (hab : [[a, b]] ⊆ [[0, r]]) :
      IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ s • F (-t)) volume a b := by
    refine (intervalIntegrable_cpow' hs).smul_continuousOn
      (hFc.comp continuous_ofReal.neg.continuousOn fun t ht ↦ ?_)
    have ht := hab ht
    rw [uIcc_of_le hr.le] at ht
    simpa [abs_of_nonneg ht.1] using ht.2
  -- For `0 < ε ≤ r` the difference of the two sides is the same expression at radius `ε`.
  have hdiff {ε : ℝ} (hε : ε ∈ Ioc 0 r) :
      (∮ z in C(0, r), z ^ s • F z) - k • ∫ t in 0..r, (t : ℂ) ^ s • F (-t) =
        (∮ z in C(0, ε), z ^ s • F z) - k • ∫ t in 0..ε, (t : ℂ) ^ s • F (-t) := by
    have hcut := circleIntegral_cpow_smul_sub_circleIntegral_cpow_smul hε.1 hε.2
      (hFc.mono sdiff_subset) (hFd.mono (sdiff_subset_sdiff_right fun z hz ↦ by
        simp only [mem_singleton_iff] at hz
        simp [hz, hε.1.le])) s
    have hεr : ε ∈ [[0, r]] := by
      rw [uIcc_of_le hr.le]
      exact ⟨hε.1.le, hε.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint (uIcc_subset_uIcc left_mem_uIcc hεr)) (hint (uIcc_subset_uIcc hεr right_mem_uIcc)),
      smul_add]
    linear_combination (norm := module) hcut
  -- That expression is `O(ε ^ (1 + Re s))`, so the difference, which does not depend on `ε`,
  -- vanishes.
  have hlim : Tendsto (fun ε : ℝ ↦
      (2 * π * Real.exp (π * |s.im|) * C + ‖k‖ * C / (1 + s.re)) * ε ^ (1 + s.re))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (1 + s.re) (Or.inr (by linarith))).const_mul
      (2 * π * Real.exp (π * |s.im|) * C + ‖k‖ * C / (1 + s.re))).tendsto
    rw [Real.zero_rpow (by linarith), mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto hlim
    (eventually_of_mem (Ioc_mem_nhdsGT hr) fun ε hε ↦ ?_)))
  rw [hdiff hε]
  exact norm_circleIntegral_cpow_smul_sub_smul_intervalIntegral_le hε.1
    (fun z hz ↦ hC z (closedBall_subset_closedBall hε.2 hz)) hs k

end TauCeti.Complex
