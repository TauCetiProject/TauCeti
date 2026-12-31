/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonIntegrable

/-!
# Complex Gaussian solutions of the heat equation

For a complex number `z`, the function

`G(t, x) = (1 - 4 z t)^(-1/2) exp (z x² / (1 - 4 z t))`

(principal branch of the power) solves the heat equation `∂ₜG = ∂ₓ²G` on the line wherever
`1 - 4 z t` lies in the slit plane, with initial values `G(0, x) = exp (z x²)`
(`TauCeti.PDE.complexGaussianHeatSolution`, `TauCeti.PDE.hasDerivAt_complexGaussianHeatSolution`).
For real `z = a` this is the real Gaussian solution `TauCeti.PDE.gaussianHeatSolution`, which blows
up at `t = 1 / (4 a)`. For `Im z ≠ 0` the number `1 - 4 z t` never leaves the slit plane, so `G` is
a solution for all real times.

## The step bound in Tychonoff's representation is sharp

A solution with `|u(t, x)| ≤ C exp (a x²)` is the heat flow of each earlier slice over time steps
`τ` with `4 a τ < 1` (`TauCeti.PDE.eq_heatCauchyPotential_of_growth`). The choice
`z = a (1 + i)`, `a > 0`, shows that this bound on the step cannot be relaxed. The real part
`u = Re G` is a smooth solution on all of `ℝ²` with

`|u(t, x)| ≤ 2^(1/4) exp (a x²)` for all `t` and `x`

(`TauCeti.PDE.norm_complexGaussianHeatSolution_le`): the real part of the exponent is
`a (1 - 8 a t) x² / |1 - 4 z t|²`, at most `a x²`, and `|1 - 4 z t|² ≥ 1 / 2`. Its initial value
`exp (a y²) cos (a y²)` is not integrable against the heat kernel `K_τ(x - ·)` once `4 a τ ≥ 1`,
because `cos (a y²)` is not integrable at infinity
(`TauCeti.not_integrableOn_Ioi_cos_mul_sq`). So for such steps the heat potential of `u(0, ·)`
vanishes identically, while `u(τ, 0) = Re (1 - 4 z τ)^(-1/2) > 0`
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
heat equation `∂ₜu = ∂ₓ²u` on the line, with initial values `exp (z x²)`. It solves the equation
where `1 - 4 z t` lies in the slit plane; elsewhere its values carry no meaning. -/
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

/-- **The Gaussian bound for `z = a (1 + i)`.** For `a ≥ 0` and all real `t` and `x`,
`‖G(t, x)‖ ≤ 2^(1/4) exp (a x²)`: the solution stays in Tychonoff's class for all times. -/
theorem norm_complexGaussianHeatSolution_le (ha : 0 ≤ a) (t x : ℝ) :
    ‖complexGaussianHeatSolution (a * (1 + I)) t x‖ ≤
      2 ^ (1 / 4 : ℝ) * Real.exp (a * x ^ 2) := by
  set w : ℂ := 1 - 4 * (a * (1 + I)) * t with hw
  have hwre : w.re = 1 - 4 * a * t := by simp [hw]
  have hwim : w.im = -(4 * a * t) := by simp [hw]
  -- `‖w‖² = (1 - 4 a t)² + 16 a² t² = 1/2 + 2 (4 a t - 1/2)² ≥ 1/2`.
  have hN : normSq w = (1 - 4 * a * t) ^ 2 + 16 * a ^ 2 * t ^ 2 := by
    rw [normSq_apply, hwre, hwim]
    ring
  have hN2 : 1 / 2 ≤ normSq w := by
    rw [hN]
    nlinarith [sq_nonneg (4 * a * t - 1 / 2)]
  have hNpos : 0 < normSq w := lt_of_lt_of_le (by norm_num) hN2
  rw [norm_complexGaussianHeatSolution, ← hw]
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  · -- `‖w‖^(-1/2) = (‖w‖²)^(-1/4) ≤ (1/2)^(-1/4) = 2^(1/4)`.
    have hsq : ‖w‖ ^ (-(1 / 2 : ℝ)) = (normSq w) ^ (-(1 / 4 : ℝ)) := by
      rw [← Complex.sq_norm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [hsq]
    calc normSq w ^ (-(1 / 4 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hN2 (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) := by
          rw [one_div 2, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  · -- `Re (z / w) = a (1 - 8 a t) / ‖w‖² ≤ a`.
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
    rw [div_re, hwre, hwim, ← add_div, div_le_iff₀ hNpos, hN]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, I_re,
      I_im]
    nlinarith [mul_nonneg ha (sq_nonneg (a * t))]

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
  · funext s
    rfl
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
  exact (hlin.continuousAt.cpow continuousAt_const hp).mul
    ((hx.continuousAt.div hlin.continuousAt (slitPlane_ne_zero hp)).cexp)

/-- The second spatial derivative of the real part is the real part of `∂ₓ²G`. -/
theorem iteratedDeriv_two_re_complexGaussianHeatSolution (z : ℂ) (t x : ℝ) :
    iteratedDeriv 2 (fun y ↦ (complexGaussianHeatSolution z t y).re) x =
      (iteratedDeriv 2 (complexGaussianHeatSolution z t) x).re := by
  -- Real parts commute with derivatives, through the continuous linear map `reCLM`.
  have hre {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
      deriv (fun y ↦ (f y).re) = fun y ↦ (deriv f y).re :=
    funext fun y ↦ (reCLM.hasFDerivAt.comp_hasDerivAt y (hf y).hasDerivAt).deriv
  have h1 : Differentiable ℝ (complexGaussianHeatSolution z t) :=
    (contDiff_complexGaussianHeatSolution z t (n := 1)).differentiable one_ne_zero
  have h2 := (contDiff_complexGaussianHeatSolution z t (n := 2)).differentiable_iteratedDeriv 1
    (by norm_num)
  rw [iteratedDeriv_one] at h2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hre h1, hre h2, iteratedDeriv_succ,
    iteratedDeriv_one]

/-- **The heat equation for the real part.** Where `1 - 4 z t` lies in the slit plane,
`∂ₜ Re G(t, x) = ∂ₓ² Re G(t, x)`. -/
theorem hasDerivAt_re_complexGaussianHeatSolution (hw : 1 - 4 * z * t ∈ slitPlane) (x : ℝ) :
    HasDerivAt (fun s ↦ (complexGaussianHeatSolution z s x).re)
      (iteratedDeriv 2 (fun y ↦ (complexGaussianHeatSolution z t y).re) x) t := by
  rw [iteratedDeriv_two_re_complexGaussianHeatSolution]
  exact reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_complexGaussianHeatSolution hw x)

/-- **The initial value has a divergent heat integral.** For `a ≥ 0` and `4 a t ≥ 1`, the datum
`exp (a y²) cos (a y²)` of `Re G` with `z = a (1 + i)` is not integrable against `K_t(x - ·)`, so
its heat potential vanishes at every `x`. -/
theorem heatCauchyPotential_re_complexGaussianHeatSolution_eq_zero (ha : 0 ≤ a)
    (hat : 1 ≤ 4 * a * t) (x : ℝ) :
    heatCauchyPotential (fun y ↦ (complexGaussianHeatSolution (a * (1 + I)) 0 y).re) t x = 0 := by
  have ha : 0 < a := lt_of_le_of_ne ha fun h ↦ by rw [← h] at hat; linarith
  have ht : 0 < t := by nlinarith
  set g : ℝ → ℝ := fun y ↦ (complexGaussianHeatSolution (a * (1 + I)) 0 y).re with hg
  have hg' (y : ℝ) : g y = Real.exp (a * y ^ 2) * Real.cos (a * y ^ 2) := by
    simp only [hg]
    rw [re_complexGaussianHeatSolution_zero]
    simp
  rw [heatCauchyPotential_eq_integral g ht]
  refine integral_undef ?_
  simp only [smul_eq_mul]
  -- It suffices to treat `x ≥ 0`: reflecting `y ↦ -y` replaces `x` by `-x`.
  wlog hx : 0 ≤ x generalizing x
  · intro h
    refine this (-x) (by linarith) ?_
    refine h.comp_neg.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [hg', even_two.neg_pow]
    congr 1
    rw [← heatKernel_neg]
    congr 1
    ring
  intro h
  -- On `y > 0`, `K_t(x - y) exp (a y²) ≥ c := (4 π t)^(-1/2) exp (-x² / (4 t))`.
  set c : ℝ := (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (4 * t)) with hc
  have hc0 : 0 < c := by positivity
  refine not_integrableOn_Ioi_cos_mul_sq (a := 0) ha.ne' ?_
  refine Integrable.mono' ((h.integrableOn (s := Ioi 0)).norm.const_mul c⁻¹)
    (by fun_prop : Continuous fun y : ℝ ↦ Real.cos (a * y ^ 2)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
  have hy0 : 0 < y := hy
  have hK : c ≤ heatKernel t (x - y) * Real.exp (a * y ^ 2) := by
    rw [heatKernel_real_apply, hc, mul_assoc ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hq : -(x - y) ^ 2 / (4 * t) + a * y ^ 2 - (-x ^ 2 / (4 * t)) =
        (2 * x * y + (4 * a * t - 1) * y ^ 2) / (4 * t) := by
      field_simp
      ring
    have : 0 ≤ (2 * x * y + (4 * a * t - 1) * y ^ 2) / (4 * t) := by
      apply div_nonneg _ (by positivity)
      nlinarith [sq_nonneg y]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hg', ← mul_assoc, abs_mul,
    abs_of_pos (mul_pos (heatKernel_pos ht _) (Real.exp_pos _)), le_inv_mul_iff₀ hc0]
  exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)

/-- **The step bound in Tychonoff's representation is sharp.** For every `a ≥ 0` there is a
smooth solution `u` of the heat equation on `ℝ²` with `|u(t, x)| ≤ 2^(1/4) exp (a x²)` everywhere
which, for no `t` with `4 a t ≥ 1`, is the heat flow `heatCauchyPotential (u 0) t` of its initial
values. Thus `TauCeti.PDE.eq_heatCauchyPotential_of_growth` fails without its hypothesis
`4 a (t - s) < 1`. The solution is the real part of `TauCeti.PDE.complexGaussianHeatSolution` with
`z = a (1 + i)`; for `a = 0` the last clause is vacuous. -/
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
    fun t x ↦ (abs_re_le_norm _).trans (norm_complexGaussianHeatSolution_le ha t x),
    fun t hat ↦ ?_⟩
  rw [heatCauchyPotential_re_complexGaussianHeatSolution_eq_zero ha hat]
  -- `u(t, 0) = Re (1 - 4 z t)^(-1/2)`, the real part of the inverse of a principal square root
  -- of a point of the slit plane, which is positive.
  have hsqrt := (cpow_one_half_re_pos_iff _).2 (hw t)
  have hpos : 0 < ((1 - 4 * z * t) ^ (-(1 / 2) : ℂ)).re := by
    rw [cpow_neg, inv_re]
    exact div_pos hsqrt (normSq_pos.2 fun h0 ↦ by rw [h0, zero_re] at hsqrt; exact hsqrt.false)
  simpa [complexGaussianHeatSolution_def] using hpos.ne'

end TauCeti.PDE
