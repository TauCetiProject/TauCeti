/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Primitives
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integrals involving the hyperbolic cosine

An integrand dominated by `C * cosh (k * t)` has a primitive bounded by
`C * cosh (k * t) / |k|` for `k ≠ 0`, in either time direction. This estimate controls
Picard iteration in a weighted space of bounded continuous functions on the whole real line.

In the other direction, `1 / cosh x ^ 2`, the derivative of `Real.tanh`, is integrable on the line
with integral `2`: `TauCeti.integrable_one_div_cosh_sq` and `TauCeti.integral_one_div_cosh_sq`.
Integration by parts then gives `∫ x sinh x / cosh x ^ 3 dx = 1`
(`TauCeti.integral_mul_sinh_div_cosh_pow_three`).
So `(cosh x)⁻¹` is square integrable (`TauCeti.memLp_inv_cosh`), which makes it the decaying
solution of `v' = -tanh(s) v`. This scalar equation describes both the kernel of `d/ds + tanh` and
the cokernel (the kernel of the formal adjoint) of `d/ds - tanh`.

For `b > 0` and `a > -b`, `(a + b * cosh u)⁻¹` is integrable on `(0, ∞)`
(`TauCeti.integrableOn_Ioi_inv_add_mul_cosh`). Its integral is evaluated for `0 ≤ b < a` by
`TauCeti.integral_Ioi_inv_add_mul_cosh`.

The hyperbolic secant `(cosh x)⁻¹` is integrable on the line (`TauCeti.integrable_inv_cosh`) and
has the elementary half-line integral `∫ₐ^∞ dx / cosh x = π - 2 arctan (exp a)`
(`TauCeti.integral_Ioi_inv_cosh`). Rescaled to the kernel `(2 cosh (x / 2))⁻¹`
(`TauCeti.integral_Ioi_inv_two_mul_cosh_half`), it evaluates the tail of the archimedean integral
over the real places in explicit formulae for discriminant bounds.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

open Real in
/-- The exponential weight after division by `cosh (b x)` preserves integrability on the
closed strip `|Re(z)| ≤ |b|`, including its boundary. -/
theorem MeasureTheory.Integrable.div_cosh_mul_exp {μ : Measure ℝ} {f : ℝ → ℂ}
    (hi : Integrable f μ) {b : ℝ} {z : ℂ} (hz : |z.re| ≤ |b|) :
    Integrable (fun x : ℝ ↦ f x / (cosh (b * x) : ℂ) * Complex.exp (z * x)) μ := by
  have hm := hi.aemeasurable
  refine (hi.norm.mul_const 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hle : cosh (z.re * x) ≤ cosh (b * x) := by
    rw [cosh_le_cosh, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg x)
  rw [norm_mul, Complex.norm_exp_mul_ofReal, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (cosh_pos _).le]
  calc
    _ ≤ ‖f x‖ / cosh (b * x) * (2 * cosh (b * x)) :=
      mul_le_mul_of_nonneg_left ((exp_le_two_mul_cosh _).trans (by gcongr)) (by positivity)
    _ = _ := by field_simp

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A hyperbolic-cosine bound on an integrand gives a hyperbolic-cosine bound on its interval
integral from zero, for either sign of the endpoint and of the rate `k ≠ 0`. Only an
almost-everywhere bound on the interval of integration is required. -/
theorem norm_intervalIntegral_le_cosh {k C : ℝ} (hk : k ≠ 0) (hC : 0 ≤ C)
    {F : ℝ → E} (t : ℝ)
    (hF : ∀ᵐ s ∂volume.restrict (uIoc 0 t), ‖F s‖ ≤ C * Real.cosh (k * s)) :
    ‖∫ s in (0 : ℝ)..t, F s‖ ≤ C * Real.cosh (k * t) / |k| := by
  have hg : Continuous fun s : ℝ ↦ C * Real.cosh (k * s) := by fun_prop
  have hderiv (s : ℝ) : HasDerivAt (fun s : ℝ ↦ C * Real.sinh (k * s) / k)
      (C * Real.cosh (k * s)) s := by
    simpa [← mul_assoc, hk] using
      (((hasDerivAt_id s).const_mul k).sinh.const_mul C).div_const k
  calc ‖∫ s in (0 : ℝ)..t, F s‖
      ≤ |∫ s in (0 : ℝ)..t, C * Real.cosh (k * s)| :=
        intervalIntegral.norm_integral_le_abs_of_norm_le hF (hg.intervalIntegrable _ _)
    _ = C * |Real.sinh (k * t)| / |k| := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hg.intervalIntegrable _ _)]
        simp [abs_div, abs_mul, abs_of_nonneg hC]
    _ ≤ C * Real.cosh (k * t) / |k| := by
        gcongr
        rw [Real.abs_sinh, ← Real.cosh_abs (k * t)]
        exact (Real.sinh_lt_cosh _).le

/-- `1 / cosh x ^ 2` is integrable on the line: it is bounded by `4 * exp (-(2 * |x|))`. -/
theorem integrable_one_div_cosh_sq : Integrable fun x : ℝ ↦ 1 / Real.cosh x ^ 2 := by
  refine ((integrable_exp_neg_mul_abs two_pos).const_mul 4).mono'
    (continuous_const.div (by fun_prop) fun x ↦
      (pow_pos (Real.cosh_pos x) 2).ne').aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.one_sub_tanh_sq]
  exact Real.one_sub_tanh_sq_le x

/-- `∫ x, 1 / cosh x ^ 2 = 2`: the integrand is the derivative of `Real.tanh`, which increases
from `-1` to `1`. -/
theorem integral_one_div_cosh_sq : ∫ x : ℝ, 1 / Real.cosh x ^ 2 = 2 := by
  rw [integral_of_hasDerivAt_of_tendsto Real.hasDerivAt_tanh integrable_one_div_cosh_sq
    Real.tendsto_tanh_atBot Real.tendsto_tanh_atTop]
  norm_num

/-- `x / cosh x ^ 2` is integrable on the line: it is bounded by `4 * (1 + |x|) * exp (-2 |x|)`. -/
theorem integrable_mul_one_div_cosh_sq : Integrable fun x : ℝ ↦ x * (1 / Real.cosh x ^ 2) := by
  refine ((integrable_one_add_abs_rpow_mul_exp_neg_mul_abs 1 two_pos).const_mul 4).mono'
    (by fun_prop) (.of_forall fun x ↦ ?_)
  have h := Real.one_sub_tanh_sq_le x
  rw [Real.one_sub_tanh_sq] at h
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Real.rpow_one]
  calc |x| * (1 / Real.cosh x ^ 2) ≤ (1 + |x|) * (4 * Real.exp (-(2 * |x|))) := by
        gcongr
        linarith
    _ = _ := by ring

/-- `x * sinh x / cosh x ^ 3` is integrable on the line, as `|sinh x| ≤ cosh x`. -/
theorem integrable_mul_sinh_div_cosh_pow_three :
    Integrable fun x : ℝ ↦ x * (Real.sinh x / Real.cosh x ^ 3) := by
  refine integrable_mul_one_div_cosh_sq.mono (by fun_prop) (.of_forall fun x ↦ ?_)
  have hc := Real.cosh_pos x
  have hs : |Real.sinh x| ≤ Real.cosh x := by
    rw [Real.abs_sinh, ← Real.cosh_abs]
    exact (Real.sinh_lt_cosh _).le
  rw [norm_mul, norm_mul]
  gcongr
  rw [norm_div, norm_div, norm_one, norm_pow, norm_pow, Real.norm_of_nonneg hc.le,
    Real.norm_eq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
  calc |Real.sinh x| * Real.cosh x ^ 2 ≤ Real.cosh x * Real.cosh x ^ 2 := by gcongr
    _ = _ := by ring

/-- `∫ x sinh x / cosh x ^ 3 dx = 1`, by parts from `∫ dx / cosh x ^ 2 = 2`. -/
theorem integral_mul_sinh_div_cosh_pow_three :
    ∫ x : ℝ, x * (Real.sinh x / Real.cosh x ^ 3) = 1 := by
  have hv (x : ℝ) : HasDerivAt (fun x ↦ -(1 / 2) * (1 / Real.cosh x ^ 2))
      (Real.sinh x / Real.cosh x ^ 3) x := by
    have hc := (Real.cosh_pos x).ne'
    simp only [one_div (_ ^ 2)]
    refine ((((Real.hasDerivAt_cosh x).fun_pow 2).fun_inv (pow_ne_zero 2 hc)).const_mul
      (-(1 / 2))).congr_deriv ?_
    field_simp
    push_cast
    ring
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ ↦ x) (u' := fun _ ↦ 1)
    (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hv x) integrable_mul_sinh_div_cosh_pow_three
    (by simpa [Pi.mul_def] using integrable_one_div_cosh_sq.const_mul (-(1 / 2)))
    (by simpa only [Pi.mul_def, mul_left_comm] using
      integrable_mul_one_div_cosh_sq.const_mul (-(1 / 2)))]
  simp only [one_mul]
  rw [integral_const_mul, integral_one_div_cosh_sq]
  norm_num

/-- `(cosh x)⁻¹` is square integrable on the line: its square `1 / cosh x ^ 2` is integrable. -/
theorem memLp_inv_cosh : MemLp (fun x : ℝ ↦ (Real.cosh x)⁻¹) 2 :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
    simpa [inv_pow, one_div] using integrable_one_div_cosh_sq

section AddMulCosh

variable {a b : ℝ}

/-- For `b > 0` and `a > -b`, the function `(a + b * cosh u)⁻¹` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_inv_add_mul_cosh (hb : 0 < b) (hab : -b < a) :
    IntegrableOn (fun u ↦ (a + b * Real.cosh u)⁻¹) (Ioi 0) := by
  have hm : 0 < min b (a + b) := lt_min hb (by linarith)
  refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul (2 / min b (a + b))).mono'
    (by fun_prop) (.of_forall fun u ↦ ?_)
  -- The denominator is at least `min b (a + b) * cosh u`, as `cosh u ≥ 1`.
  have hle : min b (a + b) * (Real.exp u / 2) ≤ a + b * Real.cosh u := by
    have h₁ := Real.one_le_cosh u
    have h₂ : Real.exp u / 2 ≤ Real.cosh u := by linarith [Real.exp_le_two_mul_cosh u]
    refine (mul_le_mul_of_nonneg_left h₂ hm.le).trans ?_
    rcases le_total 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans (by linarith)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (by nlinarith)
  have hpos : 0 < min b (a + b) * (Real.exp u / 2) := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.2 (hpos.le.trans hle))]
  refine (inv_anti₀ hpos hle).trans_eq ?_
  rw [neg_one_mul, Real.exp_neg]
  field

/-- A primitive of `(a + b * cosh u)⁻¹`. -/
private theorem hasDerivAt_log_sub_log_div_sqrt (hb : 0 < b) (hab : b < a) (u : ℝ) :
    HasDerivAt (fun u ↦ (Real.log (b * Real.exp u + (a - √(a ^ 2 - b ^ 2))) -
      Real.log (b * Real.exp u + (a + √(a ^ 2 - b ^ 2)))) / √(a ^ 2 - b ^ 2))
      (a + b * Real.cosh u)⁻¹ u := by
  have hR₀ : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hR : 0 < √(a ^ 2 - b ^ 2) := Real.sqrt_pos.2 hR₀
  have hR₂ : √(a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hR₀.le
  set R := √(a ^ 2 - b ^ 2)
  have hRa : R < a := by nlinarith
  have h₁ : 0 < b * Real.exp u + (a - R) := by have := Real.exp_pos u; nlinarith
  have ha : 0 < a := hb.trans hab
  have h₂ : 0 < b * Real.exp u + (a + R) := by positivity
  have hd (c : ℝ) : HasDerivAt (fun u ↦ b * Real.exp u + c) (b * Real.exp u) u :=
    ((Real.hasDerivAt_exp u).const_mul _).add_const c
  refine ((((hd _).log h₁.ne').sub ((hd _).log h₂.ne')).div_const R).congr_deriv ?_
  have hc : 0 < a + b * Real.cosh u := by have := Real.cosh_pos u; positivity
  rw [Real.cosh_eq, Real.exp_neg] at hc ⊢
  field_simp
  linear_combination 2 * R * hR₂

/-- `(log (b eᵘ + c) - log (b eᵘ + d)) / r → 0` as `u → ∞`. -/
private theorem tendsto_log_sub_log_div (hb : 0 < b) (c d r : ℝ) :
    Tendsto (fun u ↦ (Real.log (b * Real.exp u + c) - Real.log (b * Real.exp u + d)) / r)
      atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (((Real.tendsto_log_comp_add_sub_log c).sub (Real.tendsto_log_comp_add_sub_log d)).comp
      (Real.tendsto_exp_atTop.const_mul_atTop hb)).div_const r

/-- For `0 ≤ b < a`, `∫₀^∞ du / (a + b cosh u) = log ((a + R) / b) / R` with `R = √(a² - b²)`.
For `b = 0` both sides are `0`: the integral of a nonzero constant over `(0, ∞)` diverges. -/
theorem integral_Ioi_inv_add_mul_cosh (hb : 0 ≤ b) (hab : b < a) :
    ∫ u in Ioi 0, (a + b * Real.cosh u)⁻¹ =
      Real.log ((a + √(a ^ 2 - b ^ 2)) / b) / √(a ^ 2 - b ^ 2) := by
  rcases hb.eq_or_lt with rfl | hb
  · simp [measureReal_def]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hasDerivAt_log_sub_log_div_sqrt hb hab u)
    (integrableOn_Ioi_inv_add_mul_cosh hb (by linarith)) (tendsto_log_sub_log_div hb _ _ _)]
  have hR₀ : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hR₂ : √(a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hR₀.le
  set R := √(a ^ 2 - b ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRa : R < a := by nlinarith
  have h₁ : 0 < b + (a - R) := by linarith
  have h₂ : 0 < b + (a + R) := by linarith
  rw [Real.exp_zero, mul_one, zero_sub, ← neg_div, neg_sub, ← Real.log_div h₂.ne' h₁.ne']
  congr 2
  rw [div_eq_div_iff h₁.ne' hb.ne']
  linear_combination hR₂

end AddMulCosh

section HalfLine

/-- The hyperbolic secant `(cosh x)⁻¹` is integrable on the line: it is bounded by
`2 * exp (-|x|)`. -/
theorem integrable_inv_cosh : Integrable fun x : ℝ ↦ (Real.cosh x)⁻¹ := by
  refine ((integrable_exp_neg_mul_abs one_pos).const_mul 2).mono' (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (inv_pos.2 (Real.cosh_pos x)).le, one_mul, ← Real.cosh_abs,
    Real.exp_neg]
  have := Real.cosh_pos |x|
  field_simp
  linarith [Real.exp_le_two_mul_cosh |x|]

/-- `∫ₐ^∞ dx / cosh x = π - 2 arctan (exp a)`: the Gudermannian `2 arctan (exp x)` is a
primitive of the hyperbolic secant, with limit `π` at infinity. -/
theorem integral_Ioi_inv_cosh (a : ℝ) :
    ∫ x in Ioi a, (Real.cosh x)⁻¹ = Real.pi - 2 * Real.arctan (Real.exp a) :=
  integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ Real.hasDerivAt_two_mul_arctan_exp x)
    (fun x _ ↦ (inv_pos.2 (Real.cosh_pos x)).le) Real.tendsto_two_mul_arctan_exp_atTop

/-- The kernel `(2 cosh (x / 2))⁻¹` of the explicit formula for discriminants is integrable on
the line. -/
theorem integrable_inv_two_mul_cosh_half : Integrable fun x : ℝ ↦ (2 * Real.cosh (x / 2))⁻¹ := by
  simpa only [mul_inv] using (integrable_inv_cosh.comp_div two_ne_zero).const_mul 2⁻¹

/-- `∫ₐ^∞ dx / (2 cosh (x / 2)) = π - 2 arctan (exp (a / 2))`. -/
theorem integral_Ioi_inv_two_mul_cosh_half (a : ℝ) :
    ∫ x in Ioi a, (2 * Real.cosh (x / 2))⁻¹ = Real.pi - 2 * Real.arctan (Real.exp (a / 2)) := by
  simp_rw [mul_inv, div_eq_mul_inv, integral_const_mul,
    integral_comp_mul_right_Ioi (fun y ↦ (Real.cosh y)⁻¹) a (inv_pos.2 two_pos),
    integral_Ioi_inv_cosh, inv_inv, smul_eq_mul]
  ring

end HalfLine

end TauCeti
