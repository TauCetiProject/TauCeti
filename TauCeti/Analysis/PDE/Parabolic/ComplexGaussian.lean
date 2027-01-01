/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.OneAddOfRealMul.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonIntegrable

/-!
# Complex Gaussian solutions of the heat equation

For a complex number `z`, the function

`G(t, x) = (1 - 4 z t)^(-1/2) exp (z x² / (1 - 4 z t))`

(principal branch of the power) solves the heat equation `∂ₜG = ∂ₓ²G` on the line wherever
`1 - 4 z t` lies in the slit plane, with initial values `G(0, x) = exp (z x²)`
(`TauCeti.PDE.complexGaussianHeatSolution`, `TauCeti.PDE.hasDerivAt_complexGaussianHeatSolution`).
For real `z = a` and `4 a t ≤ 1` this is the real Gaussian solution
`TauCeti.PDE.gaussianHeatSolution`, which for `a > 0` blows up at `t = 1 / (4 a)`; its real part is
the real solution at every time (`TauCeti.PDE.complexGaussianHeatSolution_ofReal`,
`TauCeti.PDE.re_complexGaussianHeatSolution_ofReal`, in the file of the real solution, whose
calculus is derived from the complex one). For `Im z ≠ 0` the number `1 - 4 z t` never leaves the
slit plane, so `G` is a solution for all real times.

## The step bound in Tychonoff's representation is sharp

A solution with `|u(t, x)| ≤ C exp (a x²)` is the heat flow of each earlier slice over time steps
`τ` with `4 a τ < 1` (`TauCeti.PDE.eq_heatCauchyPotential_of_growth`). The choice
`z = a (1 + i)`, `a > 0`, shows that this bound on the step cannot be relaxed. The real part
`u = Re G` is a jointly continuous solution on all of `ℝ²`, smooth in `x` at each time, with

`|u(t, x)| ≤ 2^(1/4) exp (a x²)` for all `t` and `x`

(`TauCeti.PDE.norm_complexGaussianHeatSolution_mul_one_add_I_le`). This is the case of the bound
`‖G(t, x)‖ ≤ (‖z‖ / |Im z|)^(1/2) exp (‖z‖² / (2 |Im z|) · x²)`, valid for every `z` with
`Im z ≠ 0` (`TauCeti.PDE.norm_complexGaussianHeatSolution_le`): the line `1 - 4 z ℝ` stays at
distance `|Im z| / ‖z‖` from `0`, and `z / (1 - 4 z t)` runs over a circle through `0`, centred on
the imaginary axis, of diameter `‖z‖² / |Im z|`. Its initial value
`exp (a y²) cos (a y²)` is not integrable against the heat kernel `K_τ(x - ·)` once `4 a τ ≥ 1`,
because `cos (a y²)` is not integrable at infinity
(`TauCeti.not_integrableOn_Ioi_cos_mul_sq`); for a general `z` the same holds once
`4 Re z · τ ≥ 1` (`TauCeti.PDE.not_integrable_heatKernel_mul_re_complexGaussianHeatSolution`). So
for such steps the heat potential of `u(0, ·)` vanishes identically, while, for `Im z ≠ 0` such as
`z = a (1 + i)`, `u(τ, 0) = Re (1 - 4 z τ)^(-1/2) > 0`
(`TauCeti.PDE.heatCauchyPotential_re_complexGaussianHeatSolution_eq_zero`,
`TauCeti.PDE.exists_abs_le_mul_exp_ne_heatCauchyPotential`).

## References

* S. Angenent, *The heat equation — existence and uniqueness*, lecture notes for Math 819,
  University of Wisconsin, 2016.
* A. Tychonoff, *Théorèmes d'unicité pour l'équation de la chaleur*, Mat. Sb. 42 (1935),
  199–216.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Complex Filter MeasureTheory Set
open scoped ContDiff

variable {z : ℂ} {a t : ℝ}

/-- The complex Gaussian solution `G(t, x) = (1 - 4 z t)^(-1/2) exp (z x² / (1 - 4 z t))` of the
heat equation `∂ₜu = ∂ₓ²u` on the line, with initial values `exp (z x²)`. The heat equation is
proved here where `1 - 4 z t` lies in the slit plane, which for `Im z ≠ 0` is every real time; only
`1 - 4 z t = 0` is a genuine singularity. -/
def complexGaussianHeatSolution (z : ℂ) (t x : ℝ) : ℂ :=
  (1 - 4 * z * t) ^ (-(1 / 2) : ℂ) * cexp (z * x ^ 2 / (1 - 4 * z * t))

theorem complexGaussianHeatSolution_def (z : ℂ) (t x : ℝ) :
    complexGaussianHeatSolution z t x =
      (1 - 4 * z * t) ^ (-(1 / 2) : ℂ) * cexp (z * x ^ 2 / (1 - 4 * z * t)) := (rfl)

/-- At time `0` the solution is the datum `exp (z x²)`. -/
@[simp] theorem complexGaussianHeatSolution_zero (z : ℂ) (x : ℝ) :
    complexGaussianHeatSolution z 0 x = cexp (z * x ^ 2) := by
  simp [complexGaussianHeatSolution_def]

/-- The real part of the datum is `exp (Re z · x²) cos (Im z · x²)`. -/
theorem re_complexGaussianHeatSolution_zero (z : ℂ) (x : ℝ) :
    (complexGaussianHeatSolution z 0 x).re = Real.exp (z.re * x ^ 2) * Real.cos (z.im * x ^ 2) := by
  rw [complexGaussianHeatSolution_zero, exp_re, ← ofReal_pow, re_mul_ofReal, im_mul_ofReal]

/-- The norm `‖G(t, x)‖ = ‖1 - 4 z t‖^(-1/2) exp (Re (z / (1 - 4 z t)) x²)`. -/
theorem norm_complexGaussianHeatSolution (z : ℂ) (t x : ℝ) :
    ‖complexGaussianHeatSolution z t x‖ =
      ‖1 - 4 * z * t‖ ^ (-(1 / 2 : ℝ)) * Real.exp ((z / (1 - 4 * z * t)).re * x ^ 2) := by
  have hexp : (-(1 / 2) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [complexGaussianHeatSolution_def, norm_mul, hexp, norm_cpow_real, norm_exp,
    show z * (x : ℂ) ^ 2 / (1 - 4 * z * t) = ((x ^ 2 : ℝ) : ℂ) * (z / (1 - 4 * z * t)) by
      push_cast; ring, re_ofReal_mul, mul_comm (x ^ 2)]

/-- **The Gaussian bound.** For `Im z ≠ 0` and all real `t` and `x`,
`‖G(t, x)‖ ≤ (‖z‖ / |Im z|)^(1/2) exp (‖z‖² / (2 |Im z|) · x²)`: the solution stays in Tychonoff's
class for all times. -/
theorem norm_complexGaussianHeatSolution_le (hz : z.im ≠ 0) (t x : ℝ) :
    ‖complexGaussianHeatSolution z t x‖ ≤
      (‖z‖ / |z.im|) ^ (1 / 2 : ℝ) * Real.exp (‖z‖ ^ 2 / (2 * |z.im|) * x ^ 2) := by
  set w : ℂ := 1 - 4 * z * t with hw
  have hq : 0 < |z.im| := abs_pos.2 hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h ↦ hz (by simp [h])
  -- `|Im z| = |Im (conj z · w)| ≤ ‖z‖ ‖w‖`: the line `1 - 4 z ℝ` stays `|Im z| / ‖z‖` from `0`.
  have hwz : |z.im| ≤ ‖z‖ * ‖w‖ := by
    have h := abs_im_le_norm_mul_norm_one_add_ofReal_mul (-4 * z) t
    rw [show 1 + (t : ℂ) * (-4 * z) = w by rw [hw]; ring] at h
    simp only [neg_mul, neg_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, abs_neg, abs_mul,
      Nat.abs_ofNat, norm_neg, Complex.norm_mul, norm_ofNat] at h
    linarith
  have hw0 : 0 < ‖w‖ := pos_of_mul_pos_right (hq.trans_le hwz) hz0.le
  rw [norm_complexGaussianHeatSolution, ← hw]
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  · -- `‖w‖^(-1/2) ≤ (|Im z| / ‖z‖)^(-1/2) = (‖z‖ / |Im z|)^(1/2)`.
    calc ‖w‖ ^ (-(1 / 2 : ℝ)) ≤ (|z.im| / ‖z‖) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            ((div_le_iff₀ hz0).2 (by linarith [mul_comm ‖z‖ ‖w‖])) (by norm_num)
      _ = (‖z‖ / |z.im|) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  · -- `Re (z / w) = Re (z conj w) / ‖w‖²` and
    -- `‖z‖² ‖w‖² - 2 |Im z| Re (z conj w) = (4 ‖z‖² t - Re z + |Im z|)²`.
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
    have hN : 0 < normSq w := normSq_pos.2 (norm_pos_iff.1 hw0)
    have hnz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have hq2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    rw [div_re, ← add_div, div_le_div_iff₀ hN (by positivity), normSq_apply]
    simp only [hw, sub_re, sub_im, one_re, one_im, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re,
      ofReal_im]
    nlinarith [sq_nonneg (4 * (z.re ^ 2 + z.im ^ 2) * t - z.re + |z.im|)]

/-- **The Gaussian bound for `z = a (1 + i)`.** For `a ≥ 0` and all real `t` and `x`,
`‖G(t, x)‖ ≤ 2^(1/4) exp (a x²)`. -/
theorem norm_complexGaussianHeatSolution_mul_one_add_I_le (ha : 0 ≤ a) (t x : ℝ) :
    ‖complexGaussianHeatSolution (a * (1 + I)) t x‖ ≤
      2 ^ (1 / 4 : ℝ) * Real.exp (a * x ^ 2) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa [complexGaussianHeatSolution_def] using
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  -- Here `|Im z| = a` and `‖z‖ = √2 a`.
  have him : |((a : ℂ) * (1 + I)).im| = a := by simp [abs_of_pos ha]
  have hsq : ‖(a : ℂ) * (1 + I)‖ ^ 2 = 2 * a ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, I_re, I_im]
    ring
  have hnorm : ‖(a : ℂ) * (1 + I)‖ = Real.sqrt 2 * a := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]
  calc _ ≤ _ := norm_complexGaussianHeatSolution_le (by simp [ha.ne']) t x
    _ = 2 ^ (1 / 4 : ℝ) * Real.exp (a * x ^ 2) := by
      rw [him, hsq, hnorm, mul_div_cancel_right₀ _ ha.ne', Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num), show 2 * a ^ 2 / (2 * a) = a by field_simp]
      norm_num

/-- The spatial derivative `∂ₓG(t, x) = 2 z x / (1 - 4 z t) · G(t, x)`. -/
theorem hasDerivAt_complexGaussianHeatSolution_space (z : ℂ) (t x : ℝ) :
    HasDerivAt (complexGaussianHeatSolution z t)
      (2 * z * x / (1 - 4 * z * t) * complexGaussianHeatSolution z t x) x := by
  set w : ℂ := 1 - 4 * z * t
  have h : HasDerivAt (fun ξ : ℂ ↦ w ^ (-(1 / 2) : ℂ) * cexp (z * ξ ^ 2 / w))
      (w ^ (-(1 / 2) : ℂ) * (cexp (z * (x : ℂ) ^ 2 / w) * (2 * z * x / w))) (x : ℂ) := by
    refine HasDerivAt.const_mul _ (HasDerivAt.cexp ?_)
    convert ((hasDerivAt_pow 2 (x : ℂ)).const_mul z).div_const w using 1
    ring
  convert h.comp_ofReal using 1
  · exact funext fun y ↦ complexGaussianHeatSolution_def z t y
  rw [complexGaussianHeatSolution_def]
  ring

/-- The spatial second derivative
`∂ₓ²G(t, x) = (2 z / (1 - 4 z t) + (2 z x / (1 - 4 z t))²) G(t, x)`. -/
theorem iteratedDeriv_two_complexGaussianHeatSolution (z : ℂ) (t x : ℝ) :
    iteratedDeriv 2 (complexGaussianHeatSolution z t) x =
      (2 * z / (1 - 4 * z * t) + (2 * z * x / (1 - 4 * z * t)) ^ 2) *
        complexGaussianHeatSolution z t x := by
  have hd : deriv (complexGaussianHeatSolution z t) =
      fun y ↦ 2 * z * y / (1 - 4 * z * t) * complexGaussianHeatSolution z t y :=
    funext fun y ↦ (hasDerivAt_complexGaussianHeatSolution_space z t y).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * z * y / (1 - 4 * z * t)) (2 * z / (1 - 4 * z * t)) x := by
    simpa only [id, mul_one] using (((hasDerivAt_id (x : ℂ)).const_mul (2 * z)).div_const
      (1 - 4 * z * t)).comp_ofReal
  have h2 : HasDerivAt
      (fun y : ℝ ↦ 2 * z * y / (1 - 4 * z * t) * complexGaussianHeatSolution z t y) _ x :=
    hlin.mul (hasDerivAt_complexGaussianHeatSolution_space z t x)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, h2.deriv]
  ring

/-- Each time slice of the solution is smooth in space. -/
theorem contDiff_complexGaussianHeatSolution (z : ℂ) (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (complexGaussianHeatSolution z t) := by
  have h : ContDiff ℝ n fun x : ℝ ↦ (x : ℂ) := ofRealCLM.contDiff
  unfold complexGaussianHeatSolution
  exact contDiff_const.mul (((contDiff_const.mul (h.pow 2)).div_const _).cexp)

/-- **The heat equation.** Where `1 - 4 z t` lies in the slit plane, `∂ₜG(t, x) = ∂ₓ²G(t, x)`. -/
theorem hasDerivAt_complexGaussianHeatSolution (hw : 1 - 4 * z * t ∈ slitPlane) (x : ℝ) :
    HasDerivAt (fun s ↦ complexGaussianHeatSolution z s x)
      (iteratedDeriv 2 (complexGaussianHeatSolution z t) x) t := by
  have hw0 : (1 - 4 * z * t : ℂ) ≠ 0 := slitPlane_ne_zero hw
  have hlin : HasDerivAt (fun ζ : ℂ ↦ 1 - 4 * z * ζ) (-(4 * z)) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul (4 * z)).const_sub 1
  have hP := hlin.cpow_const (c := (-(1 / 2) : ℂ)) hw
  have hE : HasDerivAt (fun ζ : ℂ ↦ z * (x : ℂ) ^ 2 / (1 - 4 * z * ζ))
      (4 * z ^ 2 * (x : ℂ) ^ 2 / (1 - 4 * z * t) ^ 2) (t : ℂ) := by
    convert (hasDerivAt_const (t : ℂ) (z * (x : ℂ) ^ 2)).div hlin hw0 using 1
    ring
  rw [iteratedDeriv_two_complexGaussianHeatSolution]
  convert (hP.mul hE.cexp).comp_ofReal using 1
  · exact funext fun s ↦ complexGaussianHeatSolution_def z s x
  rw [complexGaussianHeatSolution_def, cpow_sub _ _ hw0, cpow_one]
  field_simp
  ring

/-- The solution is jointly continuous where `1 - 4 z t` lies in the slit plane. -/
theorem continuousOn_complexGaussianHeatSolution (z : ℂ) :
    ContinuousOn (Function.uncurry (complexGaussianHeatSolution z))
      {p : ℝ × ℝ | 1 - 4 * z * p.1 ∈ slitPlane} := by
  intro p hp
  rw [mem_ofPred_eq] at hp
  have hlin : Continuous fun q : ℝ × ℝ ↦ 1 - 4 * z * (q.1 : ℂ) := by fun_prop
  have hx : Continuous fun q : ℝ × ℝ ↦ z * (q.2 : ℂ) ^ 2 := by fun_prop
  refine ContinuousAt.continuousWithinAt ?_
  simp only [Function.uncurry_def, complexGaussianHeatSolution_def]
  exact (hlin.continuousAt.cpow continuousAt_const hp).mul
    ((hx.continuousAt.div hlin.continuousAt (slitPlane_ne_zero hp)).cexp)

/-- **The heat equation for the real part.** Where `1 - 4 z t` lies in the slit plane,
`∂ₜ Re G(t, x) = ∂ₓ² Re G(t, x)`. -/
theorem hasDerivAt_re_complexGaussianHeatSolution (hw : 1 - 4 * z * t ∈ slitPlane) (x : ℝ) :
    HasDerivAt (fun s ↦ (complexGaussianHeatSolution z s x).re)
      (iteratedDeriv 2 (fun y ↦ (complexGaussianHeatSolution z t y).re) x) t := by
  -- Real parts commute with iterated derivatives, through the continuous linear map `reCLM`.
  have hre : iteratedDeriv 2 (fun y ↦ (complexGaussianHeatSolution z t y).re) x =
      (iteratedDeriv 2 (complexGaussianHeatSolution z t) x).re :=
    reCLM.iteratedDeriv_comp_left (contDiff_complexGaussianHeatSolution z t (n := 2)).contDiffAt
      le_rfl
  rw [hre]
  exact reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_complexGaussianHeatSolution hw x)

/-- **The initial value has a divergent heat integral.** For `t > 0` and `4 Re z · t ≥ 1`, the
datum `exp (Re z · y²) cos (Im z · y²)` of `Re G` is not integrable against `K_t(x - ·)`, for any
real `x`. -/
theorem not_integrable_heatKernel_mul_re_complexGaussianHeatSolution (ht : 0 < t)
    (hzt : 1 ≤ 4 * z.re * t) (x : ℝ) :
    ¬ Integrable fun y ↦ heatKernel t (x - y) * (complexGaussianHeatSolution z 0 y).re := by
  simp only [re_complexGaussianHeatSolution_zero]
  -- It suffices to treat `x ≥ 0`: reflecting `y ↦ -y` replaces `x` by `-x`.
  wlog hx : 0 ≤ x generalizing x
  · intro h
    refine this (-x) (by linarith) ?_
    refine h.comp_neg.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [even_two.neg_pow]
    congr 1
    rw [← heatKernel_neg]
    congr 1
    ring
  intro h
  -- On `y > 0`, `K_t(x - y) exp (Re z · y²) ≥ c := (4 π t)^(-1/2) exp (-Re z · x²)`, because
  -- the kernel dominates the Gaussian weight `exp (-Re z · (x - y)²)` when `4 Re z · t ≥ 1`.
  have hz0 : 0 < z.re := by nlinarith
  set c : ℝ := ((4 * Real.pi * t) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-z.re * x ^ 2) with hc
  have hc0 : 0 < c := by positivity
  refine not_integrableOn_Ioi_cos_mul_sq (a := 0) (b := z.im) ?_
  refine Integrable.mono' ((h.integrableOn (s := Ioi 0)).norm.const_mul c⁻¹)
    (by fun_prop : Continuous fun y : ℝ ↦ Real.cos (z.im * y ^ 2)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
  have hy0 : 0 < y := hy
  have hK : c ≤ heatKernel t (x - y) * Real.exp (z.re * y ^ 2) := by
    have hG := exp_neg_mul_sq_le_mul_heatKernel_real ht hzt (x - y)
    rw [← inv_mul_le_iff₀ (by positivity)] at hG
    calc c ≤ ((4 * Real.pi * t) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-z.re * (x - y) ^ 2) *
          Real.exp (z.re * y ^ 2) := by
          rw [hc, mul_assoc _ (Real.exp _), ← Real.exp_add]
          gcongr
          nlinarith [mul_nonneg (mul_nonneg hz0.le hx) hy0.le]
      _ ≤ heatKernel t (x - y) * Real.exp (z.re * y ^ 2) := by gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc, abs_mul,
    abs_of_pos (mul_pos (heatKernel_pos ht _) (Real.exp_pos _)), le_inv_mul_iff₀ hc0]
  exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)

/-- For `t > 0` and `4 Re z · t ≥ 1`, the heat potential of the datum of `Re G` vanishes at every
`x`, as the junk value of the divergent integral
`TauCeti.PDE.not_integrable_heatKernel_mul_re_complexGaussianHeatSolution`. -/
theorem heatCauchyPotential_re_complexGaussianHeatSolution_eq_zero (ht : 0 < t)
    (hzt : 1 ≤ 4 * z.re * t) (x : ℝ) :
    heatCauchyPotential (fun y ↦ (complexGaussianHeatSolution z 0 y).re) t x = 0 := by
  rw [heatCauchyPotential_eq_integral _ ht]
  exact integral_undef (not_integrable_heatKernel_mul_re_complexGaussianHeatSolution ht hzt x)

/-- **The step bound in Tychonoff's representation is sharp.** For every `a ≥ 0` there is a
jointly continuous solution `u` of the heat equation on `ℝ²`, smooth in `x` at each time, with
`|u(t, x)| ≤ 2^(1/4) exp (a x²)` everywhere which, for no `t` with `4 a t ≥ 1`, is the heat flow
`heatCauchyPotential (u 0) t` of its initial values. Thus
`TauCeti.PDE.eq_heatCauchyPotential_of_growth` fails without its hypothesis `4 a (t - s) < 1`.
The solution is the real part of `TauCeti.PDE.complexGaussianHeatSolution` with `z = a (1 + i)`;
for `a = 0` the last clause is vacuous. -/
theorem exists_abs_le_mul_exp_ne_heatCauchyPotential (ha : 0 ≤ a) :
    ∃ u : ℝ → ℝ → ℝ, Continuous (Function.uncurry u) ∧ (∀ t, ContDiff ℝ ∞ (u t)) ∧
      (∀ t x, HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t) ∧
      (∀ t x, |u t x| ≤ 2 ^ (1 / 4 : ℝ) * Real.exp (a * x ^ 2)) ∧
      ∀ t, 1 ≤ 4 * a * t → u t 0 ≠ heatCauchyPotential (u 0) t 0 := by
  set z : ℂ := a * (1 + I) with hz
  have hw (t : ℝ) : 1 - 4 * z * t ∈ slitPlane := by
    rcases ha.eq_or_lt with rfl | ha
    · simp [hz]
    convert one_add_ofReal_mul_mem_slitPlane (c := -4 * z) (by simp [hz, ha.ne']) t using 1
    ring
  refine ⟨fun t x ↦ (complexGaussianHeatSolution z t x).re,
    reCLM.continuous.comp ((continuousOn_complexGaussianHeatSolution z).comp_continuous
      continuous_id fun p ↦ hw p.1),
    fun t ↦ reCLM.contDiff.comp (contDiff_complexGaussianHeatSolution z t),
    fun t x ↦ hasDerivAt_re_complexGaussianHeatSolution (hw t) x,
    fun t x ↦ (abs_re_le_norm _).trans (norm_complexGaussianHeatSolution_mul_one_add_I_le ha t x),
    fun t hat ↦ ?_⟩
  have ht : 0 < t := pos_of_mul_pos_right (by linarith : 0 < 4 * a * t) (by positivity)
  rw [heatCauchyPotential_re_complexGaussianHeatSolution_eq_zero ht (by simpa [hz] using hat)]
  -- `u(t, 0) = Re (1 - 4 z t)^(-1/2)`, the real part of the inverse of a principal square root
  -- of a point of the slit plane, which is positive.
  have hpos : 0 < ((1 - 4 * z * t) ^ (-(1 / 2) : ℂ)).re := by
    rw [cpow_neg, Complex.inv_re_pos]
    exact (cpow_one_half_re_pos_iff _).2 (hw t)
  simpa [complexGaussianHeatSolution_def] using hpos.ne'

end TauCeti.PDE
