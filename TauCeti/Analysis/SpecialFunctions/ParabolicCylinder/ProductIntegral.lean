/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# The product of two parabolic cylinder functions as a hyperbolic integral

For `−½ < Re a` and every complex `z`, the product of Weber's functions `U(a, z)` and `U(a, −z)`
is a single integral of an elementary function,

`U(a, z) U(a, −z) = √2/Γ(½ + a) ∫₀^∞ e^{−2at − z² tanh(t)/2}/√(sinh 2t) dt`.

At `−a` and `i z` the left side is, up to a Gamma factor, a sum of two squares
(`TauCeti.parabolicCylinderV_sq_add_sq`). This gives DLMF 12.12.4: for `Re a < ½`,

`U(a, z)² + Ū(a, z)² = 2^{3/2}/π · Γ(½ − a) ∫₀^∞ e^{2at + z² tanh(t)/2}/√(sinh 2t) dt`,

where `Ū(a, z) = Γ(½ − a) V(a, z)` (DLMF 12.2.21). It is the analogue for Weber's equation of
Nicholson's integral for `J_ν² + Y_ν²`.

## Main results

* `TauCeti.integrableOn_cexp_mul_tanh_div_sqrt_sinh`: the integrals converge absolutely.
* `TauCeti.parabolicCylinderU_mul_parabolicCylinderU_neg_eq_integral`: the product formula.
* `TauCeti.parabolicCylinderU_sq_add_sq_eq_integral`: DLMF 12.12.4.

## Proof

Write both factors as Laplace integrals (DLMF 12.5.1), in variables `s` and `r`, and pass to
`u = s − r` and `p = s r`, so that `ds dr = du dp/√(u² + 4p)`. The Laplace transform

`1/√(u² + 4p) = 1/(2√π) ∫₀^∞ x^{−1/2} e^{−(u²/4 + p) x} dx`

turns the integral in `p` into a Gamma integral and the integral in `u` into a Gaussian one. The
substitution `x = e^{2t} − 1` in the remaining integral gives the formula.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.12](https://dlmf.nist.gov/12.12),
  equation 12.12.4, and [§12.2(vi)](https://dlmf.nist.gov/12.2.vi), equation 12.2.21.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-! ### The Gaussian subordination of `1/√(u² + 4p)` -/

/-- The Laplace transform of `x^{-1/2}`. -/
private theorem integral_inv_sqrt_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), (√x)⁻¹ * Real.exp (-(c * x)) = √(π / c) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hc
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
    one_div_mul_eq_div] at h
  rw [← h]
  norm_num [Real.inv_sqrt_eq_rpow]

/-- `1/√(u² + 4p)` as a Laplace transform. -/
private theorem inv_sqrt_eq_integral (u : ℝ) {p : ℝ} (hp : 0 < p) :
    (√(u ^ 2 + 4 * p))⁻¹ =
      (2 * √π)⁻¹ * ∫ x in Ioi (0 : ℝ), (√x)⁻¹ * Real.exp (-((u ^ 2 / 4 + p) * x)) := by
  rw [integral_inv_sqrt_mul_exp_neg_mul (by positivity),
    show u ^ 2 + 4 * p = 2 ^ 2 * (u ^ 2 / 4 + p) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq zero_le_two, Real.sqrt_div Real.pi_pos.le]
  field_simp

/-- `e^{-p} p^{α - 1} x^{-1/2} e^{-(u²/4 + p) x}` is integrable in `(p, x)` on the quadrant. -/
private theorem integrable_cpow_mul_cexp_mul_inv_sqrt {α : ℂ} (hα : 0 < α.re) {u : ℝ}
    (hu : u ≠ 0) :
    Integrable (fun q : ℝ × ℝ => ((q.1 : ℂ) ^ (α - 1) * cexp (-q.1)) *
      (((√q.2)⁻¹ * Real.exp (-(u ^ 2 / 4 * q.2)) : ℝ) : ℂ) * cexp (-(q.1 * q.2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have h₁ : Integrable (fun p : ℝ => (p : ℂ) ^ (α - 1) * cexp (-p))
      (volume.restrict (Ioi 0)) := by
    exact (GammaIntegral_convergent hα).congr_fun (fun p _ => by simp [mul_comm])
      measurableSet_Ioi
  have h₂ : Integrable (fun x : ℝ => (√x)⁻¹ * Real.exp (-(u ^ 2 / 4 * x)))
      (volume.restrict (Ioi 0)) := by
    refine .of_integral_ne_zero ?_
    rw [integral_inv_sqrt_mul_exp_neg_mul (by positivity)]
    positivity
  refine (h₁.mul_prod h₂.ofReal).mul_bdd (c := 1) (by fun_prop) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
    with q ⟨(h₁ : 0 < q.1), (h₂ : 0 < q.2)⟩
  rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (by nlinarith)

/-- The integral in `p = r (r + u)` as an integral over the subordination variable. -/
private theorem integral_inv_sqrt_mul_cpow_mul_cexp {α : ℂ} (hα : 0 < α.re) {u : ℝ} (hu : u ≠ 0) :
    ∫ p in Ioi (0 : ℝ), ((√(u ^ 2 + 4 * p))⁻¹ : ℝ) * ((p : ℂ) ^ (α - 1) * cexp (-p)) =
      ((2 * √π)⁻¹ : ℝ) * Gamma α * ∫ x in Ioi (0 : ℝ),
        ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) * cexp (-(u ^ 2 / 4 * x)) := by
  calc
    _ = ((2 * √π)⁻¹ : ℝ) * ∫ p in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        ((p : ℂ) ^ (α - 1) * cexp (-p)) *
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
        (((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) * cexp (-(u ^ 2 / 4 * x))) := by
      rw [integral_integral_swap (integrable_cpow_mul_cexp_mul_inv_sqrt hα hu)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      have h := integral_cpow_mul_exp_neg_mul_Ioi hα (r := 1 + x) (by positivity)
      rw [one_div, inv_cpow_ofReal_nonneg (by positivity), ← cpow_neg, mul_comm] at h
      rw [mul_right_comm, mul_left_comm, ← h, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      have hexp : cexp (-(((1 + x : ℝ) : ℂ) * p)) = cexp (-p) * cexp (-(p * x)) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      simp only [hexp]
      push_cast
      ring
    _ = _ := by rw [integral_const_mul, mul_assoc]

/-- The integrand of the product formula in the subordination variable `x = e^{2t} - 1`. -/
private theorem integrableOn_subordinated {α : ℂ} (hα : 0 < α.re) (c : ℂ) :
    IntegrableOn (fun x : ℝ => ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) *
      (((√(2 + x))⁻¹ : ℝ) * cexp (c / (2 + x : ℝ)))) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_one_add_rpow (a := 1 / 2) (by norm_num) hα).const_mul
    (Real.exp (‖c‖ / 2))
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h₁ : ‖cexp (c / (2 + x : ℝ))‖ ≤ Real.exp (‖c‖ / 2) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    linarith
  have h₂ : (√(2 + x))⁻¹ ≤ (1 + x) ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    gcongr
    linarith
  rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re,
    Real.inv_sqrt_eq_rpow, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, neg_add_rev,
    Real.rpow_add (by positivity)]
  calc _ ≤ x ^ ((1 / 2 : ℝ) - 1) * (1 + x) ^ (-α.re) *
        ((1 + x) ^ (-(1 / 2) : ℝ) * Real.exp (‖c‖ / 2)) := by gcongr
    _ = _ := by ring

/-- The integrand of the last two integrals, over `u ∈ ℝ` and `x > 0`, is integrable. -/
private theorem integrable_subordinated_mul_cexp {α : ℂ} (hα : 0 < α.re) (w : ℂ) :
    Integrable (fun q : ℝ × ℝ => ((√q.2)⁻¹ : ℝ) * ((1 + q.2 : ℝ) : ℂ) ^ (-α) *
      cexp (-((2 + q.2 : ℝ) / 4) * q.1 ^ 2 + -w * q.1 + 0))
      (volume.prod (volume.restrict (Ioi 0))) := by
  -- Half of the Gaussian absorbs `e^{-w u}`, up to the factor `e^{(Re w)²}`.
  have hbound : Integrable (fun q : ℝ × ℝ => Real.exp (w.re ^ 2) *
      ((√q.2)⁻¹ * (1 + q.2) ^ (-α.re) * Real.exp (-((1 + q.2) / 4) * q.1 ^ 2)))
      (volume.prod (volume.restrict (Ioi 0))) := by
    refine .const_mul ((integrable_prod_iff'
      (Measurable.aestronglyMeasurable (by fun_prop))).2 ⟨?_, ?_⟩) _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    · refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_one_add_rpow (a := 1 / 2)
        (by norm_num) hα).const_mul √(4 * π)) (fun x (hx : 0 < x) => ?_) measurableSet_Ioi
      have h₄ (u : ℝ) : ‖(√x)⁻¹ * (1 + x) ^ (-α.re) * Real.exp (-((1 + x) / 4) * u ^ 2)‖ =
          (√x)⁻¹ * (1 + x) ^ (-α.re) * Real.exp (-((1 + x) / 4) * u ^ 2) :=
        Real.norm_of_nonneg (by positivity)
      simp only [h₄]
      rw [integral_const_mul, integral_gaussian, Real.inv_sqrt_eq_rpow,
        show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, neg_add_rev, Real.rpow_add (by positivity),
        Real.rpow_neg (by positivity) (1 / 2), ← Real.sqrt_eq_rpow, div_div_eq_mul_div,
        mul_comm π 4, Real.sqrt_div (by positivity)]
      ring
  refine hbound.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
    with q (hq : 0 < q.2)
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
    norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, norm_exp, mul_left_comm,
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hre : (-((2 + q.2 : ℝ) / 4) * q.1 ^ 2 + -w * q.1 + 0 : ℂ).re =
      -((2 + q.2) / 4) * q.1 ^ 2 - w.re * q.1 := by
    rw [← ofReal_pow, ← ofReal_ofNat 4, ← ofReal_div, ← ofReal_neg, ← ofReal_mul]
    simp only [add_re, ofReal_re, re_mul_ofReal, neg_re, zero_re]
    ring
  rw [hre]
  nlinarith [sq_nonneg (q.1 / 2 + w.re)]

/-- The Gaussian integral in the difference variable `u`, exchanged with the subordination. -/
private theorem integral_cexp_mul_integral_subordinated {α : ℂ} (hα : 0 < α.re) (w : ℂ) :
    ∫ u : ℝ, cexp (-(u ^ 2 / 2) - w * u) * ∫ x in Ioi (0 : ℝ),
        ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) * cexp (-(u ^ 2 / 4 * x)) =
      (2 * √π : ℝ) * ∫ x in Ioi (0 : ℝ), ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) *
        (((√(2 + x))⁻¹ : ℝ) * cexp (w ^ 2 / (2 + x : ℝ))) := by
  simp_rw [← integral_const_mul]
  have hexp (u x : ℝ) : cexp (-(u ^ 2 / 2) - w * u) *
      (((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) * cexp (-(u ^ 2 / 4 * x))) =
      ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) *
        cexp (-((2 + x : ℝ) / 4) * u ^ 2 + -w * u + 0) := by
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [hexp]
  rw [integral_integral_swap (integrable_subordinated_mul_cexp hα w)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have hx' : (0 : ℝ) < 2 + x := by linarith
  have hsqrt : ((π : ℂ) / - -((2 + x : ℝ) / 4)) ^ (1 / 2 : ℂ) =
      ((2 * √π : ℝ) : ℂ) * ((√(2 + x))⁻¹ : ℝ) := by
    rw [neg_neg, div_div_eq_mul_div, mul_comm, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, div_eq_mul_inv, ofReal_mul]
  have hx₀ : ((2 + x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx'.ne'
  rw [integral_const_mul, integral_cexp_quadratic (by simpa using by positivity), hsqrt,
    show (0 : ℂ) - (-w) ^ 2 / (4 * -((2 + x : ℝ) / 4)) = w ^ 2 / (2 + x : ℝ) by field]
  ring

/-- The product of the Laplace integrals of `U(a, w)` and `U(a, -w)`, with `α = a + ½`. -/
private theorem integral_mul_integral_neg {α : ℂ} (hα : 0 < α.re) (w : ℂ) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * cexp (-(s : ℂ) ^ 2 / 2 - w * s)) *
        ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (α - 1) * cexp (-(r : ℂ) ^ 2 / 2 - -w * r) =
      Gamma α * ∫ x in Ioi (0 : ℝ), ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) *
        (((√(2 + x))⁻¹ : ℝ) * cexp (w ^ 2 / (2 + x : ℝ))) := by
  have hint (z : ℂ) : IntegrableOn
      (fun s : ℝ => (s : ℂ) ^ (α - 1) * cexp (-(s : ℂ) ^ 2 / 2 - z * s)) (Ioi 0) := by
    convert integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (b := 1 / 2) (by norm_num) hα z
      using 5
    ring
  have hinner {u : ℝ} (hu : u ≠ 0) : ∫ r in Ioi (max 0 (-u)),
      ((r : ℂ) ^ (α - 1) * cexp (-(r : ℂ) ^ 2 / 2 - -w * r)) *
        (((u + r : ℝ) : ℂ) ^ (α - 1) * cexp (-((u + r : ℝ) : ℂ) ^ 2 / 2 - w * (u + r : ℝ))) =
      ((2 * √π)⁻¹ : ℝ) * Gamma α * (cexp (-(u ^ 2 / 2) - w * u) * ∫ x in Ioi (0 : ℝ),
        ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) * cexp (-(u ^ 2 / 4 * x))) := by
    have hsub := setIntegral_Ioi_comp_mul_add (fun p => (p : ℂ) ^ (α - 1) * cexp (-p)) u
    simp only [real_smul] at hsub
    rw [mul_left_comm, ← integral_inv_sqrt_mul_cpow_mul_cexp hα hu, ← hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h₁ : 0 < r := (le_max_left _ _).trans_lt hr
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_comm u r, ofReal_mul, ofReal_mul_cpow h₁.le,
      mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hprod := integral_integral_Ioi_comp_add (ContinuousLinearMap.mul ℝ ℂ) (hint (-w)) (hint w)
  simp only [ContinuousLinearMap.mul_apply'] at hprod
  rw [mul_comm, ← hprod, integral_congr_ae (g := fun u : ℝ => ((2 * √π)⁻¹ : ℝ) * Gamma α *
    (cexp (-(u ^ 2 / 2) - w * u) * ∫ x in Ioi (0 : ℝ),
      ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) * cexp (-(u ^ 2 / 4 * x))))
    ((Measure.ae_ne volume 0).mono fun u hu => hinner hu), integral_const_mul,
    integral_cexp_mul_integral_subordinated hα, ← mul_assoc, mul_right_comm _ (Gamma α),
    ← ofReal_mul, inv_mul_cancel₀ (by positivity), ofReal_one, one_mul]

/-! ### The substitution `x = e^{2t} - 1` -/

/-- `x ↦ e^{2t} - 1` maps `(0, ∞)` onto itself. -/
private theorem image_exp_two_mul_sub_one :
    (fun t : ℝ => Real.exp (2 * t) - 1) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht : 0 < t, rfl⟩
    exact sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  · intro (hx : 0 < x)
    refine ⟨Real.log (1 + x) / 2, half_pos (Real.log_pos (by linarith)), ?_⟩
    simp only
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith), add_sub_cancel_left]

/-- The derivative of the substitution `x = e^{2t} - 1`. -/
private theorem hasDerivAt_exp_two_mul_sub_one (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (2 * t) - 1) (2 * Real.exp (2 * t)) t := by
  simpa [mul_comm] using (((hasDerivAt_id' t).const_mul 2).exp).sub_const 1

/-- The substitution `x = e^{2t} - 1` is injective. -/
private theorem injOn_exp_two_mul_sub_one : InjOn (fun t : ℝ => Real.exp (2 * t) - 1) (Ioi 0) :=
  fun s _ t _ h => by simpa using h

/-- `√x √(2 + x) = √2 eᵗ √(sinh 2t)` for `x = e^{2t} - 1`, inverted. -/
private theorem inv_sqrt_mul_inv_sqrt_exp_two_mul_sub_one {t : ℝ} (ht : 0 < t) :
    (√(Real.exp (2 * t) - 1))⁻¹ * (√(2 + (Real.exp (2 * t) - 1)))⁻¹ =
      (√2 * Real.exp t * √(Real.sinh (2 * t)))⁻¹ := by
  have hsub : 0 < Real.exp (2 * t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  rw [← mul_inv, ← Real.sqrt_mul hsub.le, ← Real.sqrt_sq (Real.exp_pos t).le,
    ← Real.sqrt_mul zero_le_two, ← Real.sqrt_mul (by positivity), Real.sinh_eq, Real.exp_neg,
    ← Real.exp_natCast_mul, Nat.cast_ofNat]
  congr 2
  field_simp
  ring

/-- `1/(2 + x) = (1 - tanh t)/2` for `x = e^{2t} - 1`. -/
private theorem inv_exp_two_mul_add_one (t : ℝ) :
    (2 + (Real.exp (2 * t) - 1))⁻¹ = (1 - Real.tanh t) / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, two_mul,
    Real.exp_add, show 2 + (Real.exp t * Real.exp t - 1) = Real.exp t * Real.exp t + 1 by ring]
  field_simp
  ring

/-- The subordinated integrand after the substitution `x = e^{2t} - 1`. -/
private theorem abs_smul_subordinated_comp (α c : ℂ) {t : ℝ} (ht : 0 < t) :
    |2 * Real.exp (2 * t)| • (((√(Real.exp (2 * t) - 1))⁻¹ : ℝ) *
        ((1 + (Real.exp (2 * t) - 1) : ℝ) : ℂ) ^ (-α) *
        (((√(2 + (Real.exp (2 * t) - 1)))⁻¹ : ℝ) *
          cexp (c / (2 + (Real.exp (2 * t) - 1) : ℝ)))) =
      √2 * cexp (c / 2) *
        (cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) / √(Real.sinh (2 * t))) := by
  have hsinh : 0 < Real.sinh (2 * t) := Real.sinh_pos_iff.2 (by linarith)
  have hpow : ((1 + (Real.exp (2 * t) - 1) : ℝ) : ℂ) ^ (-α) = cexp (-(2 * α * t)) := by
    rw [add_sub_cancel, cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne'), ← ofReal_log
      (Real.exp_pos _).le, Real.log_exp]
    push_cast
    ring_nf
  have htanh : (c / (2 + (Real.exp (2 * t) - 1) : ℝ) : ℂ) = c / 2 - c * Real.tanh t / 2 := by
    rw [div_eq_mul_inv, ← ofReal_inv, inv_exp_two_mul_add_one]
    push_cast
    ring
  have hexp : (Real.exp (2 * t) : ℂ) * cexp (-(2 * α * t)) * cexp (c / 2 - c * Real.tanh t / 2) =
      cexp (c / 2) * Real.exp t * cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) := by
    rw [ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    push_cast
    ring_nf
  have hsq : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  have hs₀ : (√(Real.sinh (2 * t)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hsinh).ne'
  have he₀ : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have h2₀ : (√2 : ℂ) ≠ 0 := left_ne_zero_of_mul (hsq.trans_ne two_ne_zero)
  have hroot' := congrArg ((↑) : ℝ → ℂ) (inv_sqrt_mul_inv_sqrt_exp_two_mul_sub_one ht)
  rw [ofReal_mul, ofReal_inv (_ * _), ofReal_mul, ofReal_mul] at hroot'
  rw [abs_of_pos (by positivity), real_smul, hpow, htanh, mul_mul_mul_comm, hroot', ofReal_mul,
    ofReal_ofNat]
  generalize cexp (-(2 * α * t)) = A at *
  generalize cexp (c / 2 - c * Real.tanh t / 2) = B at *
  generalize cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) = C at *
  field_simp
  linear_combination 2 * hexp - cexp (c / 2) * Real.exp t * C * hsq

/-- The subordinated integral in the variable `t = log (1 + x) / 2`. -/
private theorem integral_subordinated_eq (α c : ℂ) :
    ∫ x in Ioi (0 : ℝ), ((√x)⁻¹ : ℝ) * ((1 + x : ℝ) : ℂ) ^ (-α) *
        (((√(2 + x))⁻¹ : ℝ) * cexp (c / (2 + x : ℝ))) =
      √2 * cexp (c / 2) * ∫ t in Ioi (0 : ℝ),
        cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) / √(Real.sinh (2 * t)) := by
  conv_lhs => rw [← image_exp_two_mul_sub_one]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hasDerivAt_exp_two_mul_sub_one t).hasDerivWithinAt) injOn_exp_two_mul_sub_one,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_smul_subordinated_comp α c ht

/-! ### The product formula -/

/-- The integrand `e^{2at + c tanh(t)/2}/√(sinh 2t)` of DLMF 12.12.4, where `c = z²`, is integrable
on `(0, ∞)` for `Re a < ½` and every complex `c`. -/
theorem integrableOn_cexp_mul_tanh_div_sqrt_sinh {a : ℂ} (ha : a.re < 1 / 2) (c : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (2 * a * t + c * Real.tanh t / 2) / √(Real.sinh (2 * t)))
      (Ioi 0) := by
  have h := integrableOn_subordinated (α := 1 / 2 - a) (by simpa using ha) (-c)
  rw [← image_exp_two_mul_sub_one, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun t _ => (hasDerivAt_exp_two_mul_sub_one t).hasDerivWithinAt)
    injOn_exp_two_mul_sub_one] at h
  have h' := h.congr_fun (fun t ht => abs_smul_subordinated_comp _ _ ht) measurableSet_Ioi
  rw [IntegrableOn, integrable_const_mul_iff (by simp)] at h'
  refine h'.congr (.of_forall fun t => ?_)
  ring_nf

/-- **A product formula for `U`**: for `−½ < Re a` and every complex `z`,
`U(a, z) U(a, −z) = √2/Γ(½ + a) ∫₀^∞ e^{−2at − z² tanh(t)/2}/√(sinh 2t) dt`. The integral converges
absolutely, by `TauCeti.integrableOn_cexp_mul_tanh_div_sqrt_sinh` at `−a` and `−z²`. -/
theorem parabolicCylinderU_mul_parabolicCylinderU_neg_eq_integral {a : ℂ} (ha : -1 / 2 < a.re)
    (z : ℂ) :
    parabolicCylinderU a z * parabolicCylinderU a (-z) = √2 / Gamma (1 / 2 + a) *
      ∫ t in Ioi (0 : ℝ), cexp (-2 * a * t - z ^ 2 * Real.tanh t / 2) /
        √(Real.sinh (2 * t)) := by
  have hα : 0 < (1 / 2 + a).re := by simp; linarith
  have hΓ := Gamma_ne_zero_of_re_pos hα
  have h := integral_mul_integral_neg hα z
  rw [integral_subordinated_eq, show 1 / 2 + a - 1 = a - 1 / 2 by ring,
    show 1 - 2 * (1 / 2 + a) = -2 * a by ring] at h
  have hexp : cexp (-z ^ 2 / 4) * cexp (-z ^ 2 / 4) * cexp (z ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    ring_nf
  rw [parabolicCylinderU_eq_integral ha, parabolicCylinderU_eq_integral ha, neg_sq,
    mul_mul_mul_comm, h]
  generalize ∫ t in Ioi (0 : ℝ), cexp (-2 * a * t - z ^ 2 * Real.tanh t / 2) /
    √(Real.sinh (2 * t)) = J
  generalize Gamma (1 / 2 + a) = G at *
  linear_combination (norm := skip) √2 / G * J * hexp
  field

/-- **The integral for `U² + Ū²`** (DLMF 12.12.4): for `Re a < ½` and every complex `z`,
`U(a, z)² + Ū(a, z)² = 2^{3/2}/π · Γ(½ − a) ∫₀^∞ e^{2at + z² tanh(t)/2}/√(sinh 2t) dt`, where
`Ū(a, z) = Γ(½ − a) V(a, z)` (DLMF 12.2.21). The integral converges absolutely
(`TauCeti.integrableOn_cexp_mul_tanh_div_sqrt_sinh`). -/
theorem parabolicCylinderU_sq_add_sq_eq_integral {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) :
    parabolicCylinderU a z ^ 2 + (Gamma (1 / 2 - a) * parabolicCylinderV a z) ^ 2 =
      (2 : ℂ) ^ (3 / 2 : ℂ) / π * Gamma (1 / 2 - a) *
        ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + z ^ 2 * Real.tanh t / 2) /
          √(Real.sinh (2 * t)) := by
  have hΓ : Gamma (1 / 2 - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hV := parabolicCylinderV_sq_add_sq a z
  have hU := parabolicCylinderU_mul_parabolicCylinderU_neg_eq_integral (a := -a)
    (by simp; linarith) (I * z)
  have hpow : (2 : ℂ) ^ (3 / 2 : ℂ) = 2 * √2 := by
    rw [show (3 / 2 : ℂ) = 1 + ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      cpow_add _ _ two_ne_zero, cpow_one, ← ofReal_ofNat, ← ofReal_cpow zero_le_two,
      ← Real.sqrt_eq_rpow]
  have hint : ∫ t in Ioi (0 : ℝ), cexp (-2 * -a * t - (I * z) ^ 2 * Real.tanh t / 2) /
      √(Real.sinh (2 * t)) = ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + z ^ 2 * Real.tanh t / 2) /
        √(Real.sinh (2 * t)) := by
    simp only [mul_pow, I_sq]
    ring_nf
  rw [hint, ← sub_eq_add_neg] at hU
  rw [hU] at hV
  rw [hpow]
  generalize ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + z ^ 2 * Real.tanh t / 2) /
    √(Real.sinh (2 * t)) = J at *
  generalize Gamma (1 / 2 - a) = G at *
  field_simp at hV ⊢
  linear_combination hV

end TauCeti
