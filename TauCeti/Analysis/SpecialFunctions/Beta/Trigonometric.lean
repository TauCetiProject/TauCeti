/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Trigonometric and hyperbolic forms of Euler's Beta integral

Euler's Beta integral `∫₀¹ t^(a-1) (1 - t)^(b-1) dt = Γ(a) Γ(b) / Γ(a + b)` and its second kind
`∫₀^∞ y^(s-1) (1 + y)^(-c) dy = Γ(s) Γ(c - s) / Γ(c)` take other classical shapes under a change
of variables. This file proves two of them for complex parameters, with principal powers of
positive real bases:

* the trigonometric form (DLMF 5.12.2), by the substitution `t = sin² θ`: for `Re a > 0` and
  `Re b > 0`,
  `∫₀^{π/2} sin^(2a-1) θ cos^(2b-1) θ dθ = Γ(a) Γ(b) / (2 Γ(a + b))`;
* the hyperbolic form (DLMF 5.12.7), by the substitution `y = e^{2t}` in the second kind: for
  `|Re b| < Re a`,
  `∫₀^∞ cosh (2bt) / cosh^(2a) t dt = 4^(a-1) Γ(a + b) Γ(a - b) / Γ(2a)`.

The hyperbolic form is the even part of the two-sided integral
`∫_ℝ e^{2bt} / cosh^(2a) t dt = 2^(2a-1) Γ(a + b) Γ(a - b) / Γ(2a)`, which is proved first.

## Main results

* `Complex.integral_sin_cpow_mul_cos_cpow`, with
  `Complex.intervalIntegrable_sin_cpow_mul_cos_cpow`: the trigonometric form.
* `TauCeti.integral_sin_rpow_mul_cos_rpow`, with
  `TauCeti.intervalIntegrable_sin_rpow_mul_cos_rpow`: the trigonometric form for real parameters,
  `∫₀^{π/2} sin^(2a-1) θ cos^(2b-1) θ dθ = Β(a, b) / 2` for `a, b > 0`.
* `Complex.integral_exp_div_cosh_cpow`, with `Complex.integrable_exp_div_cosh_cpow`: the
  two-sided hyperbolic integral.
* `Complex.integral_cosh_div_cosh_cpow`, with `Complex.integrableOn_cosh_div_cosh_cpow`: the
  hyperbolic form.
* `TauCeti.integral_cosh_rpow_neg`: the real specialization `∫_ℝ cosh(t)^{-p} dt = Β(1/2, p/2)`
  for `p > 0`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  equation (1.1.21).
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, §12.42.
* NIST Digital Library of Mathematical Functions, equations 5.12.2 and 5.12.7,
  <https://dlmf.nist.gov/5.12>.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Interval Real

namespace Complex

/-- The derivative of `sin² θ` is `2 sin θ cos θ`. -/
private lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  simpa [mul_assoc] using (Real.hasDerivAt_sin θ).fun_pow 2

/-- The Jacobian `2 sin θ cos θ` of `θ ↦ sin² θ` is nonnegative on `[0, π / 2]`. -/
private lemma two_sin_mul_cos_nonneg {θ : ℝ}
    (hθ : θ ∈ Icc (min 0 (π / 2)) (max 0 (π / 2))) :
    0 ≤ 2 * Real.sin θ * Real.cos θ := by
  rw [min_eq_left (by positivity), max_eq_right (by positivity)] at hθ
  have := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  positivity

/-- For `x > 0`, the principal powers satisfy `x · (x²)^(s - 1) = x^(2s - 1)`. -/
private lemma ofReal_mul_sq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * ((x ^ 2 : ℝ) : ℂ) ^ (s - 1) = (x : ℂ) ^ (2 * s - 1) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [show 2 * s - 1 = 1 + 2 * (s - 1) by ring, cpow_add _ _ hx0, cpow_one, ofReal_pow,
    TauCeti.ofReal_pow_cpow hx.le]
  norm_num

/-- The integrand `t^(a-1) (1 - t)^(b-1)` of Euler's Beta integral `betaIntegral a b`. -/
private noncomputable def betaIntegrand (a b : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1)

/-- The Beta integrand at `sin² θ`, times the Jacobian `2 sin θ cos θ`, is twice the
trigonometric integrand. -/
private lemma two_sin_mul_cos_smul_beta {a b : ℂ} {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    (2 * Real.sin θ * Real.cos θ) • betaIntegrand a b (Real.sin θ ^ 2) =
      2 * ((Real.sin θ : ℂ) ^ (2 * a - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1)) := by
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos : 1 - ((Real.sin θ ^ 2 : ℝ) : ℂ) = ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
    rw [Real.cos_sq', ofReal_sub, ofReal_one]
  rw [betaIntegrand, hcos, real_smul, ← ofReal_mul_sq_cpow hs, ← ofReal_mul_sq_cpow hc]
  push_cast
  ring

/-- On `(0, π / 2]` the substituted Beta integrand agrees almost everywhere with twice the
trigonometric integrand; the two can differ only at the endpoint `π / 2`. -/
private lemma sin_cpow_mul_cos_cpow_ae_eq (a b : ℂ) :
    (fun θ : ℝ => (2 * Real.sin θ * Real.cos θ) • betaIntegrand a b (Real.sin θ ^ 2)) =ᵐ[
      volume.restrict (Ι 0 (π / 2))]
      fun θ => 2 * ((Real.sin θ : ℂ) ^ (2 * a - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1)) := by
  rw [uIoc_of_le (by positivity), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Filter.Eventually.of_forall fun θ hθ => two_sin_mul_cos_smul_beta hθ)

/-- The substitution `t = sin² θ` maps `[0, π / 2]` monotonically onto `[0, 1]`: the integrand
`2 sin θ cos θ · g (sin² θ)` is integrable exactly when `g` is integrable on `[0, 1]`, and the two
integrals agree. -/
private lemma sin_sq_substitution (g : ℝ → ℂ) :
    (IntervalIntegrable (fun θ => (2 * Real.sin θ * Real.cos θ) • g (Real.sin θ ^ 2)) volume 0
        (π / 2) ↔ IntervalIntegrable g volume 0 1) ∧
      ∫ θ in (0 : ℝ)..(π / 2), (2 * Real.sin θ * Real.cos θ) • g (Real.sin θ ^ 2) =
        ∫ t in (0 : ℝ)..1, g t := by
  have hf : ContinuousOn (fun θ : ℝ => Real.sin θ ^ 2) [[0, π / 2]] := by fun_prop
  have hff' : ∀ θ ∈ Ioo (min 0 (π / 2)) (max 0 (π / 2)),
      HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    fun θ _ => hasDerivAt_sin_sq θ
  have hf' : ∀ θ ∈ Ioo (min 0 (π / 2)) (max 0 (π / 2)), 0 ≤ 2 * Real.sin θ * Real.cos θ :=
    fun θ hθ => two_sin_mul_cos_nonneg (Ioo_subset_Icc_self hθ)
  simpa using And.intro (integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := g) hf hff' hf')
    (integral_deriv_smul_comp_of_deriv_nonneg (g := g) hf hff' hf')

/-- The integrand `sin^(2a-1) θ cos^(2b-1) θ` of the trigonometric Beta integral is
integrable on `[0, π / 2]` when `Re a > 0` and `Re b > 0`. -/
theorem intervalIntegrable_sin_cpow_mul_cos_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntervalIntegrable
      (fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * a - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1))
      volume 0 (π / 2) := by
  have h := (sin_sq_substitution (betaIntegrand a b)).1.2 (betaIntegral_convergent ha hb)
  have h2 := (h.congr_ae (sin_cpow_mul_cos_cpow_ae_eq a b)).const_mul (1 / 2 : ℂ)
  simpa only [← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero' ℂ), one_mul] using h2

/-- **The trigonometric form of Euler's Beta integral** (DLMF 5.12.2): for `Re a > 0` and
`Re b > 0`,
`∫₀^{π/2} sin^(2a-1) θ cos^(2b-1) θ dθ = Γ(a) Γ(b) / (2 Γ(a + b))`. -/
theorem integral_sin_cpow_mul_cos_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ θ in (0 : ℝ)..(π / 2),
        (Real.sin θ : ℂ) ^ (2 * a - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1) =
      1 / 2 * (Gamma a * Gamma b / Gamma (a + b)) := by
  have hΓ : Gamma (a + b) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [add_re]; positivity)
  have h : _ = betaIntegral a b := (sin_sq_substitution (betaIntegrand a b)).2
  rw [integral_congr_ae_restrict (sin_cpow_mul_cos_cpow_ae_eq a b),
    intervalIntegral.integral_const_mul] at h
  rw [Gamma_mul_Gamma_eq_betaIntegral ha hb, mul_div_cancel_left₀ _ hΓ, ← h]
  ring

/-! ### The hyperbolic form -/

/-- `cosh t` factors as `2⁻¹ e^{-t} (1 + e^{2t})`, a product of positive reals. -/
private lemma cosh_eq_mul_exp (t : ℝ) :
    Real.cosh t = 2⁻¹ * (Real.exp (-t) * (1 + Real.exp (2 * t))) := by
  rw [Real.one_add_exp_two_mul, Real.exp_neg]
  field_simp

/-- After the substitution `y = e^{2t}`, the integrand `e^{2bt} / cosh^{2a} t` is
`2^{2a} e^{2t} y^{a + b - 1} (1 + y)^{-2a}`. -/
private lemma exp_div_cosh_cpow_eq (a b : ℂ) (t : ℝ) :
    cexp (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a) =
      (2 : ℂ) ^ (2 * a) * (Real.exp (2 * t) •
        (((Real.exp (2 * t) : ℝ) : ℂ) ^ (a + b - 1) *
          (1 + ((Real.exp (2 * t) : ℝ) : ℂ)) ^ (-(2 * a)))) := by
  set y : ℂ := ((Real.exp (2 * t) : ℝ) : ℂ)
  -- The power splits over the positive real factors `2⁻¹`, `e^{-t}` and `1 + y` of `cosh t`.
  have hcosh : (Real.cosh t : ℂ) ^ (2 * a) =
      ((2 : ℂ) ^ (2 * a))⁻¹ * (cexp (-t * (2 * a)) * (1 + y) ^ (2 * a)) := by
    have h2 : ((2 : ℝ) : ℂ).arg ≠ π := by
      rw [arg_ofReal_of_nonneg zero_le_two]; exact Real.pi_ne_zero.symm
    have h1y : ((1 + Real.exp (2 * t) : ℝ) : ℂ) = 1 + y := by rw [ofReal_add, ofReal_one]
    rw [cosh_eq_mul_exp, ofReal_mul, ofReal_mul_cpow (by norm_num), ofReal_inv, inv_cpow _ _ h2,
      ofReal_mul, ofReal_mul_cpow (Real.exp_pos _).le, TauCeti.ofReal_exp_cpow, h1y]
    norm_num
  -- The numerator is the Jacobian `e^{2t}` times `y^{a+b-1}`, up to the factor `e^{-2at}`.
  have hexp : cexp (2 * b * t) = Real.exp (2 * t) * y ^ (a + b - 1) * cexp (-t * (2 * a)) := by
    rw [TauCeti.ofReal_exp_cpow, ofReal_exp, ← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  rw [hcosh, hexp, real_smul, cpow_neg]
  field_simp

/-- The substitution `y = e^{2t}` on the whole line: the integral of `e^{2t} G(e^{2t})` is half
the integral of `G` over `(0, ∞)`. -/
private lemma integral_exp_two_mul_smul (G : ℝ → ℂ) :
    ∫ t : ℝ, Real.exp (2 * t) • G (Real.exp (2 * t)) = 2⁻¹ * ∫ y in Ioi 0, G y := by
  rw [Measure.integral_comp_mul_left (fun x => Real.exp x • G (Real.exp x)) 2,
    integral_comp_exp G, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), real_smul]
  norm_num

/-- The condition `|Re b| < Re a` places `a + b` in the strip `0 < Re s < Re (2a)` of the second
Beta integral with parameter `2a`. -/
private lemma re_add_pos_and_lt {a b : ℂ} (hab : |b.re| < a.re) :
    0 < (a + b).re ∧ (a + b).re < (2 * a).re := by
  have := abs_lt.1 hab
  simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  constructor <;> linarith

/-- The integrand `e^{2bt} / cosh^{2a} t` is integrable on `ℝ` when `|Re b| < Re a`. -/
theorem integrable_exp_div_cosh_cpow {a b : ℂ} (hab : |b.re| < a.re) :
    Integrable fun t : ℝ => cexp (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a) := by
  obtain ⟨h1, h2⟩ := re_add_pos_and_lt hab
  have hG := integrableOn_cpow_mul_one_add_cpow_neg h1 h2
  refine ((((integrable_comp_exp _).2 hG).comp_mul_left' two_ne_zero).const_mul
    ((2 : ℂ) ^ (2 * a))).congr (Filter.Eventually.of_forall fun t => ?_)
  exact (exp_div_cosh_cpow_eq a b t).symm

/-- **The two-sided hyperbolic Beta integral**: for `|Re b| < Re a`,
`∫_ℝ e^{2bt} / cosh^{2a} t dt = 2^{2a-1} Γ(a + b) Γ(a - b) / Γ(2a)`. -/
theorem integral_exp_div_cosh_cpow {a b : ℂ} (hab : |b.re| < a.re) :
    ∫ t : ℝ, cexp (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a) =
      (2 : ℂ) ^ (2 * a - 1) * (Gamma (a + b) * Gamma (a - b) / Gamma (2 * a)) := by
  obtain ⟨h1, h2⟩ := re_add_pos_and_lt hab
  simp_rw [exp_div_cosh_cpow_eq a b]
  rw [MeasureTheory.integral_const_mul,
    integral_exp_two_mul_smul fun y : ℝ => (y : ℂ) ^ (a + b - 1) * (1 + (y : ℂ)) ^ (-(2 * a)),
    integral_cpow_mul_one_add_cpow_neg h1 h2, show 2 * a - (a + b) = a - b by ring,
    cpow_sub _ _ two_ne_zero, cpow_one]
  ring

/-- `cosh (2bt)` is the average of `e^{2bt}` and `e^{-2bt}`, so the hyperbolic integrand is the
even part of `e^{2bt} / cosh^{2a} t`. -/
private lemma cosh_div_cosh_cpow_eq (a b : ℂ) (t : ℝ) :
    cosh (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a) =
      2⁻¹ * (cexp (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a) +
        cexp (2 * b * (-t : ℝ)) / (Real.cosh (-t) : ℂ) ^ (2 * a)) := by
  rw [Real.cosh_neg, ofReal_neg, mul_neg, ← add_div, ← two_cosh]
  ring

/-- The hyperbolic integrand `cosh (2bt) / cosh^{2a} t` is integrable on `(0, ∞)` when
`|Re b| < Re a`. -/
theorem integrableOn_cosh_div_cosh_cpow {a b : ℂ} (hab : |b.re| < a.re) :
    IntegrableOn (fun t : ℝ => cosh (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a)) (Ioi 0) := by
  have hi := integrable_exp_div_cosh_cpow hab
  simp_rw [cosh_div_cosh_cpow_eq a b]
  exact ((hi.add hi.comp_neg).const_mul _).integrableOn

/-- **The hyperbolic form of Euler's Beta integral** (DLMF 5.12.7): for `|Re b| < Re a`,
`∫₀^∞ cosh (2bt) / cosh^{2a} t dt = 4^{a-1} Γ(a + b) Γ(a - b) / Γ(2a)`. -/
theorem integral_cosh_div_cosh_cpow {a b : ℂ} (hab : |b.re| < a.re) :
    ∫ t in Ioi (0 : ℝ), cosh (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a) =
      (4 : ℂ) ^ (a - 1) * (Gamma (a + b) * Gamma (a - b) / Gamma (2 * a)) := by
  set f : ℝ → ℂ := fun t => cexp (2 * b * t) / (Real.cosh t : ℂ) ^ (2 * a)
  have hi : Integrable f := integrable_exp_div_cosh_cpow hab
  -- The even part `f t + f (-t)` integrates over `(0, ∞)` to the two-sided integral of `f`.
  have heven : ∫ t in Ioi (0 : ℝ), (f t + f (-t)) = ∫ t, f t := by
    rw [integral_add hi.integrableOn hi.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero,
      add_comm, intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  -- `2^{2a-1} = 2 · 4^{a-1}`, since `4^{a-1} = (2²)^{a-1} = 2^{2(a-1)}`.
  have h4 : (2 : ℂ) ^ (2 * a - 1) = 2 * 4 ^ (a - 1) := by
    have h : (4 : ℂ) ^ (a - 1) = 2 ^ (2 * (a - 1)) := by
      rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) ^ 2 by norm_num, TauCeti.ofReal_pow_cpow zero_le_two]
      norm_num
    rw [show 2 * a - 1 = 2 * (a - 1) + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one, h, mul_comm]
  simp_rw [cosh_div_cosh_cpow_eq a b]
  rw [MeasureTheory.integral_const_mul, heven, integral_exp_div_cosh_cpow hab, h4]
  ring

end Complex

namespace TauCeti

/-- On `[0, π / 2]` the complex powers of `sin θ` and `cos θ` with real exponents are the real
powers. -/
private lemma sin_cpow_mul_cos_cpow_eqOn_ofReal (a b : ℝ) :
    EqOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * (a : ℂ) - 1) * (Real.cos θ : ℂ) ^ (2 * (b : ℂ) - 1))
      (fun θ => ((Real.sin θ ^ (2 * a - 1) * Real.cos θ ^ (2 * b - 1) : ℝ) : ℂ))
      [[0, π / 2]] := by
  intro θ hθ
  rw [uIcc_of_le (by positivity)] at hθ
  have hs : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  simp [Complex.ofReal_cpow hs, Complex.ofReal_cpow hc]

/-- The integrand `sin^(2a-1) θ cos^(2b-1) θ` of the trigonometric Beta integral is integrable on
`[0, π / 2]` for real `a, b > 0`. -/
theorem intervalIntegrable_sin_rpow_mul_cos_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun θ => Real.sin θ ^ (2 * a - 1) * Real.cos θ ^ (2 * b - 1))
      volume 0 (π / 2) := by
  have h := (Complex.intervalIntegrable_sin_cpow_mul_cos_cpow (a := a) (b := b) ha hb).congr
    ((sin_cpow_mul_cos_cpow_eqOn_ofReal a b).mono uIoc_subset_uIcc)
  rw [intervalIntegrable_iff] at h ⊢
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h.re

/-- **The trigonometric form of Euler's Beta integral** for real parameters `a, b > 0`:
`∫₀^{π/2} sin^(2a-1) θ cos^(2b-1) θ dθ = Β(a, b) / 2`. -/
theorem integral_sin_rpow_mul_cos_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ (2 * a - 1) * Real.cos θ ^ (2 * b - 1) =
      ProbabilityTheory.beta a b / 2 := by
  have h := Complex.integral_sin_cpow_mul_cos_cpow (a := a) (b := b) ha hb
  rw [intervalIntegral.integral_congr (sin_cpow_mul_cos_cpow_eqOn_ofReal a b),
    intervalIntegral.integral_ofReal, ← Complex.ofReal_add] at h
  simp only [Complex.Gamma_ofReal] at h
  rw [ProbabilityTheory.beta]
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  ring

/-- **The integral of a power of `sech`.** For `p > 0`, `∫ cosh(t)^{-p} dt = Β(1/2, p/2)`.
This is the real specialization of `Complex.integral_exp_div_cosh_cpow` at `a = p / 2`,
`b = 0`. -/
theorem integral_cosh_rpow_neg {p : ℝ} (hp : 0 < p) :
    ∫ t : ℝ, Real.cosh t ^ (-p) = ProbabilityTheory.beta (1 / 2) (p / 2) := by
  have hab : |(0 : ℂ).re| < ((p / 2 : ℝ) : ℂ).re := by simp [hp]
  have h := Complex.integral_exp_div_cosh_cpow hab
  have h2a : 2 * ((p / 2 : ℝ) : ℂ) = (p : ℂ) := by push_cast; ring
  have hlhs : ∫ t : ℝ, Complex.exp (2 * 0 * t) / (Real.cosh t : ℂ) ^ (2 * ((p / 2 : ℝ) : ℂ)) =
      ((∫ t : ℝ, Real.cosh t ^ (-p) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [h2a, mul_zero, zero_mul, Complex.exp_zero, one_div]
    rw [← Complex.cpow_neg, ← Complex.ofReal_neg, Complex.ofReal_cpow (Real.cosh_pos t).le]
  rw [hlhs, h2a, add_zero, sub_zero, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  rw [ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self, ProbabilityTheory.beta,
    show 2 * (p / 2) - 1 = p - 1 by ring, show p / 2 + p / 2 = p by ring]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow zero_le_two,
    Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one] using h

end TauCeti
