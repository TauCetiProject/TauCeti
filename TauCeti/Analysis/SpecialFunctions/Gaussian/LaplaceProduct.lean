/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The product of two half-line Gaussian–Laplace integrals at opposite parameters

For `0 < Re b` and `0 < Re α`, write `L(w) = ∫₀^∞ s^{α-1} e^{-b s² - w s} ds`. This file proves

`L(w) L(-w) = Γ(α) ∫₀^∞ x^{-1/2} (2b + x)^{-α} (4b + x)^{-1/2} e^{w²/(4b + x)} dx`

for every complex `w`. For real `α` and `b` and imaginary `w` the left side is `|L(w)|²`, the
squared modulus of the Fourier transform of `s^{α-1} e^{-b s²}` on the half-line.

## Main results

* `TauCeti.integrableOn_inv_sqrt_mul_cpow_mul_cexp_div_Ioi`: the integral on the right converges
  absolutely.
* `TauCeti.integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_mul_neg`: the product formula.

## Proof

In the variables `s` and `r` of the two factors, pass to `u = s − r` and `p = s r`, so that
`ds dr = du dp/√(u² + 4p)`. The Laplace transform

`1/√(u² + 4p) = 1/(2√π) ∫₀^∞ x^{−1/2} e^{−(u²/4 + p) x} dx`

turns the integral in `p` into a Gamma integral and the integral in `u` into a Gaussian one.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

variable {b α : ℂ}

/-- `1/√(u² + 4p)` as a Laplace transform. -/
private theorem inv_sqrt_eq_integral (u : ℝ) {p : ℝ} (hp : 0 < p) :
    (√(u ^ 2 + 4 * p))⁻¹ =
      (2 * √π)⁻¹ * ∫ x in Ioi (0 : ℝ), (√x)⁻¹ * Real.exp (-((u ^ 2 / 4 + p) * x)) := by
  rw [integral_inv_sqrt_mul_exp_neg_mul_Ioi,
    show u ^ 2 + 4 * p = 2 ^ 2 * (u ^ 2 / 4 + p) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq zero_le_two, Real.sqrt_div Real.pi_pos.le]
  field_simp

/-- `e^{-2bp} p^{α - 1} x^{-1/2} e^{-(u²/4 + p) x}` is integrable in `(p, x)` on the quadrant. -/
private theorem integrable_cpow_mul_cexp_mul_inv_sqrt (hb : 0 < b.re) (hα : 0 < α.re) {u : ℝ}
    (hu : u ≠ 0) :
    Integrable (fun q : ℝ × ℝ => ((q.1 : ℂ) ^ (α - 1) * cexp (-(2 * b * q.1))) *
      (((√q.2)⁻¹ * Real.exp (-(u ^ 2 / 4 * q.2)) : ℝ) : ℂ) * cexp (-(q.1 * q.2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have h₁ : Integrable (fun p : ℝ => (p : ℂ) ^ (α - 1) * cexp (-(2 * b * p)))
      (volume.restrict (Ioi 0)) :=
    integrableOn_cpow_mul_exp_neg_mul_Ioi hα (by simpa using hb)
  have h₂ : Integrable (fun x : ℝ => (√x)⁻¹ * Real.exp (-(u ^ 2 / 4 * x)))
      (volume.restrict (Ioi 0)) := by
    refine .of_integral_ne_zero ?_
    rw [integral_inv_sqrt_mul_exp_neg_mul_Ioi]
    positivity
  refine (h₁.mul_prod h₂.ofReal).mul_bdd (c := 1) (by fun_prop) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
    with q ⟨(h₁ : 0 < q.1), (h₂ : 0 < q.2)⟩
  rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (by nlinarith)

/-- The integral in `p = r (r + u)` as an integral over the subordination variable. -/
private theorem integral_inv_sqrt_mul_cpow_mul_cexp (hb : 0 < b.re) (hα : 0 < α.re) {u : ℝ}
    (hu : u ≠ 0) :
    ∫ p in Ioi (0 : ℝ), ((√(u ^ 2 + 4 * p))⁻¹ : ℝ) *
        ((p : ℂ) ^ (α - 1) * cexp (-(2 * b * p))) =
      ((2 * √π)⁻¹ : ℝ) * Gamma α * ∫ x in Ioi (0 : ℝ),
        ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) * cexp (-(u ^ 2 / 4 * x)) := by
  calc
    _ = ((2 * √π)⁻¹ : ℝ) * ∫ p in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        ((p : ℂ) ^ (α - 1) * cexp (-(2 * b * p))) *
          (((√x)⁻¹ * Real.exp (-(u ^ 2 / 4 * x)) : ℝ) : ℂ) * cexp (-(p * x)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun p (hp : 0 < p) => ?_
      simp only [mul_assoc]
      rw [inv_sqrt_eq_integral u hp, ofReal_mul, ← integral_complex_ofReal, integral_const_mul,
        integral_const_mul, mul_assoc, mul_comm (∫ _ in _, _), mul_assoc]
      congr 4 with x
      simp only [ofReal_mul, mul_assoc]
      congr 1
      rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    _ = ((2 * √π)⁻¹ : ℝ) * ∫ x in Ioi (0 : ℝ), Gamma α *
        (((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) * cexp (-(u ^ 2 / 4 * x))) := by
      rw [integral_integral_swap (integrable_cpow_mul_cexp_mul_inv_sqrt hb hα hu)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      have hre : 0 < (2 * b + x).re := by
        simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re]
        positivity
      have h := integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα hre
      rw [mul_right_comm, mul_left_comm, ← h, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      have hexp : cexp (-((2 * b + x) * p)) = cexp (-(2 * b * p)) * cexp (-(p * x)) := by
        rw [← Complex.exp_add]
        ring_nf
      simp only [hexp]
      push_cast
      ring
    _ = _ := by rw [integral_const_mul, mul_assoc]

/-- A Gaussian majorant over `u ∈ ℝ` and `x > 0`, for the integrand of the last two integrals. -/
private theorem integrable_gaussian_majorant {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ) :
    Integrable (fun q : ℝ × ℝ =>
      (√q.2)⁻¹ * (1 + q.2) ^ (-σ) * Real.exp (-(m * (1 + q.2) / 4) * q.1 ^ 2))
      (volume.prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  · refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_one_add_rpow (a := 1 / 2)
      (by norm_num) hσ).const_mul √(4 * π / m)) (fun x (hx : 0 < x) => ?_) measurableSet_Ioi
    have h₄ (u : ℝ) : ‖(√x)⁻¹ * (1 + x) ^ (-σ) * Real.exp (-(m * (1 + x) / 4) * u ^ 2)‖ =
        (√x)⁻¹ * (1 + x) ^ (-σ) * Real.exp (-(m * (1 + x) / 4) * u ^ 2) :=
      Real.norm_of_nonneg (by positivity)
    simp only [h₄]
    rw [integral_const_mul, integral_gaussian, Real.inv_sqrt_eq_rpow,
      show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, neg_add_rev, Real.rpow_add (by positivity),
      Real.rpow_neg (by positivity) (1 / 2), ← Real.sqrt_eq_rpow,
      show π / (m * (1 + x) / 4) = 4 * π / m / (1 + x) by field,
      Real.sqrt_div (x := 4 * π / m) (by positivity)]
    ring

/-- The integrand of the last two integrals, over `u ∈ ℝ` and `x > 0`, is integrable. -/
private theorem integrable_subordinated_mul_cexp (hb : 0 < b.re) (hα : 0 < α.re) (w : ℂ) :
    Integrable (fun q : ℝ × ℝ => ((√q.2)⁻¹ : ℝ) * (2 * b + q.2) ^ (-α) *
      cexp (-((4 * b + q.2) / 4) * q.1 ^ 2 + -w * q.1 + 0))
      (volume.prod (volume.restrict (Ioi 0))) := by
  -- `2 Re b + x` is at least `m (1 + x)`.
  obtain ⟨m, hm, hm₁, hmb⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ 2 * b.re :=
    ⟨min 1 (2 * b.re), by positivity, min_le_left _ _, min_le_right _ _⟩
  -- Half of the Gaussian absorbs `e^{-w u}`, up to the factor `e^{(Re w)²/(2 Re b)}`.
  have hbound : Integrable (fun q : ℝ × ℝ =>
      m ^ (-α.re) * Real.exp (π * |(-α).im|) * Real.exp (w.re ^ 2 / (2 * b.re)) *
      ((√q.2)⁻¹ * (1 + q.2) ^ (-α.re) * Real.exp (-(m * (1 + q.2) / 4) * q.1 ^ 2)))
      (volume.prod (volume.restrict (Ioi 0))) :=
    (integrable_gaussian_majorant hm hα).const_mul _
  refine hbound.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
    with q (hq : 0 < q.2)
  have hle : m * (1 + q.2) ≤ 2 * b.re + q.2 := by nlinarith
  have hpow : ‖(2 * b + q.2) ^ (-α)‖ ≤
      m ^ (-α.re) * (1 + q.2) ^ (-α.re) * Real.exp (π * |(-α).im|) := by
    refine (norm_cpow_le_mul_exp _ _).trans ?_
    rw [← Real.mul_rpow hm.le (by positivity), neg_re]
    gcongr ?_ * _
    refine Real.rpow_le_rpow_of_nonpos (by positivity) (hle.trans ?_) (by linarith)
    simpa using re_le_norm (2 * b + q.2)
  have hexp : ‖cexp (-((4 * b + q.2) / 4) * q.1 ^ 2 + -w * q.1 + 0)‖ ≤
      Real.exp (w.re ^ 2 / (2 * b.re)) * Real.exp (-(m * (1 + q.2) / 4) * q.1 ^ 2) := by
    have hre : (-((4 * b + q.2) / 4) * q.1 ^ 2 + -w * q.1 + 0 : ℂ).re =
        -((4 * b.re + q.2) / 4) * q.1 ^ 2 - w.re * q.1 := by
      rw [← ofReal_pow, ← ofReal_ofNat 4]
      simp only [add_re, re_mul_ofReal, neg_re, zero_re, div_ofReal_re, re_ofReal_mul, ofReal_re]
      ring
    rw [norm_exp, hre, ← Real.exp_add, Real.exp_le_exp]
    have hsq : w.re ^ 2 / (2 * b.re) + b.re / 2 * q.1 ^ 2 + w.re * q.1 =
        (w.re + b.re * q.1) ^ 2 / (2 * b.re) := by field
    have : 0 ≤ (w.re + b.re * q.1) ^ 2 / (2 * b.re) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg q.1)]
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (√q.2)⁻¹ * (m ^ (-α.re) * (1 + q.2) ^ (-α.re) * Real.exp (π * |(-α).im|)) *
        (Real.exp (w.re ^ 2 / (2 * b.re)) * Real.exp (-(m * (1 + q.2) / 4) * q.1 ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- The Gaussian integral in the difference variable `u`. -/
private theorem integral_subordinated_mul_cexp (hb : 0 < b.re) (α w : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ u : ℝ, ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) *
        cexp (-((4 * b + x) / 4) * u ^ 2 + -w * u + 0) =
      (2 * √π : ℝ) * (((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) *
        ((4 * b + x) ^ (-(1 / 2) : ℂ) * cexp (w ^ 2 / (4 * b + x)))) := by
  have hre : 0 < (4 * b + x).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re]
    positivity
  have hx₀ : 4 * b + x ≠ 0 := fun h => by simp [h] at hre
  have hsqrt : ((π : ℂ) / - -((4 * b + x) / 4)) ^ (1 / 2 : ℂ) =
      ((2 * √π : ℝ) : ℂ) * (4 * b + x) ^ (-(1 / 2) : ℂ) := by
    have harg : (4 * b + x).arg ≠ π := (mem_slitPlane_iff_arg.1 (.inl hre)).1
    rw [neg_neg, show (π : ℂ) / ((4 * b + x) / 4) = ((2 ^ 2 * π : ℝ) : ℂ) * (4 * b + x)⁻¹ by
      push_cast; field, ofReal_mul_cpow (by positivity), inv_cpow _ _ harg, ← cpow_neg,
      ← ofReal_sqrt_eq_cpow (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hre' : (-((4 * b + x) / 4)).re < 0 := by
    rw [neg_re, ← ofReal_ofNat 4, div_ofReal_re]
    simpa using by positivity
  rw [integral_const_mul, integral_cexp_quadratic hre', hsqrt,
    show (0 : ℂ) - (-w) ^ 2 / (4 * -((4 * b + x) / 4)) = w ^ 2 / (4 * b + x) by field]
  ring

/-- For `0 < Re b`, `0 < Re α` and every complex `c`, the function
`x ↦ x^{-1/2} (2b + x)^{-α} (4b + x)^{-1/2} e^{c/(4b + x)}` is integrable on `(0, ∞)`. At `c = w²`
it is the integrand of `TauCeti.integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_mul_neg`. -/
theorem integrableOn_inv_sqrt_mul_cpow_mul_cexp_div_Ioi (hb : 0 < b.re) (hα : 0 < α.re) (c : ℂ) :
    IntegrableOn (fun x : ℝ => ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) *
      ((4 * b + x) ^ (-(1 / 2) : ℂ) * cexp (c / (4 * b + x)))) (Ioi 0) := by
  have h := (integrable_subordinated_mul_cexp hb hα (Complex.sqrt c)).integral_prod_right
  have h' := IntegrableOn.congr_fun h
    (fun x hx => integral_subordinated_mul_cexp hb α (Complex.sqrt c) hx) measurableSet_Ioi
  rw [IntegrableOn, integrable_const_mul_iff
    (isUnit_iff_ne_zero.2 (ofReal_ne_zero.2 (by positivity)))] at h'
  simpa only [IntegrableOn, Complex.sq_sqrt] using h'

/-- The Gaussian integral in the difference variable `u`, exchanged with the subordination. -/
private theorem integral_cexp_mul_integral_subordinated (hb : 0 < b.re) (hα : 0 < α.re) (w : ℂ) :
    ∫ u : ℝ, cexp (-(b * u ^ 2) - w * u) * ∫ x in Ioi (0 : ℝ),
        ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) * cexp (-(u ^ 2 / 4 * x)) =
      (2 * √π : ℝ) * ∫ x in Ioi (0 : ℝ), ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) *
        ((4 * b + x) ^ (-(1 / 2) : ℂ) * cexp (w ^ 2 / (4 * b + x))) := by
  simp_rw [← integral_const_mul]
  have hexp (u x : ℝ) : cexp (-(b * u ^ 2) - w * u) *
      (((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) * cexp (-(u ^ 2 / 4 * x))) =
      ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) *
        cexp (-((4 * b + x) / 4) * u ^ 2 + -w * u + 0) := by
    rw [mul_left_comm, ← Complex.exp_add]
    ring_nf
  simp_rw [hexp]
  rw [integral_integral_swap (integrable_subordinated_mul_cexp hb hα w)]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx =>
    integral_subordinated_mul_cexp hb α w hx

/-- **The product of two half-line Gaussian–Laplace integrals at opposite parameters**: for
`0 < Re b`, `0 < Re α` and every complex `w`, the integral `L(w) = ∫₀^∞ s^{α-1} e^{-b s² - w s} ds`
satisfies `L(w) L(-w) = Γ(α) ∫₀^∞ x^{-1/2} (2b + x)^{-α} (4b + x)^{-1/2} e^{w²/(4b + x)} dx`. The
integral on the right converges absolutely
(`TauCeti.integrableOn_inv_sqrt_mul_cpow_mul_cexp_div_Ioi`). -/
theorem integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_mul_neg (hb : 0 < b.re) (hα : 0 < α.re)
    (w : ℂ) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * cexp (-b * (s : ℂ) ^ 2 - w * s)) *
        ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (α - 1) * cexp (-b * (r : ℂ) ^ 2 - -w * r) =
      Gamma α * ∫ x in Ioi (0 : ℝ), ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) *
        ((4 * b + x) ^ (-(1 / 2) : ℂ) * cexp (w ^ 2 / (4 * b + x))) := by
  have hint := integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hα
  have hinner {u : ℝ} (hu : u ≠ 0) : ∫ r in Ioi (max 0 (-u)),
      ((r : ℂ) ^ (α - 1) * cexp (-b * (r : ℂ) ^ 2 - -w * r)) *
        (((u + r : ℝ) : ℂ) ^ (α - 1) * cexp (-b * ((u + r : ℝ) : ℂ) ^ 2 - w * (u + r : ℝ))) =
      ((2 * √π)⁻¹ : ℝ) * Gamma α * (cexp (-(b * u ^ 2) - w * u) * ∫ x in Ioi (0 : ℝ),
        ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) * cexp (-(u ^ 2 / 4 * x))) := by
    have hsub := setIntegral_Ioi_comp_mul_add
      (fun p => (p : ℂ) ^ (α - 1) * cexp (-(2 * b * p))) u
    simp only [real_smul] at hsub
    rw [mul_left_comm, ← integral_inv_sqrt_mul_cpow_mul_cexp hb hα hu, ← hsub,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h₁ : 0 < r := (le_max_left _ _).trans_lt hr
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_comm u r, ofReal_mul, ofReal_mul_cpow h₁.le,
      mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hprod := integral_integral_Ioi_comp_add (ContinuousLinearMap.mul ℝ ℂ) (hint (-w)) (hint w)
  simp only [ContinuousLinearMap.mul_apply'] at hprod
  rw [mul_comm, ← hprod, integral_congr_ae (g := fun u : ℝ => ((2 * √π)⁻¹ : ℝ) * Gamma α *
    (cexp (-(b * u ^ 2) - w * u) * ∫ x in Ioi (0 : ℝ),
      ((√x)⁻¹ : ℝ) * (2 * b + x) ^ (-α) * cexp (-(u ^ 2 / 4 * x))))
    ((Measure.ae_ne volume 0).mono fun u hu => hinner hu), integral_const_mul,
    integral_cexp_mul_integral_subordinated hb hα, ← mul_assoc, mul_right_comm _ (Gamma α),
    ← ofReal_mul, inv_mul_cancel₀ (by positivity), ofReal_one, one_mul]

end TauCeti
