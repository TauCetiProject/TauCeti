/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.RateFamily
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Laplace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.HalfLine
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.KummerLaplace
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Laplace and Mellin transforms of the incomplete Gamma functions

The Laplace and Mellin integrals of `P(b, ·)`, `γ(b, ·)` and `Γ(b, ·)` over `(0, ∞)`, DLMF
8.14.1–8.14.6. Each formula comes with the integrability of its integrand, so that none of them
rests on the value `0` which Lean assigns to a divergent integral.

The two general formulas are those with the weight `x^{a−1} e^{−sx}`:

```text
∫₀^∞ x^{a−1} e^{−sx} γ(b, x) dx = Γ(a + b) / (b (1 + s)^{a+b}) F(1, a + b; 1 + b; 1/(1 + s)),
∫₀^∞ x^{a−1} e^{−sx} Γ(b, x) dx = Γ(a + b) / (a (1 + s)^{a+b}) F(1, a + b; 1 + a; s/(1 + s)).
```

For the first, `γ(b, x)` is `Γ(b) x^b e^{−x} 𝐅(1; b + 1; x)`, and the series of `𝐅` is integrated
term by term. For the second, `Γ(b, x) = x^b ∫₀^∞ (1 + v)^{b−1} e^{−(1+v)x} dv`; Fubini's theorem
turns the transform into `Γ(a + b) ∫₀^∞ (1 + v)^{b−1} (1 + s + v)^{−(a+b)} dv`, which is Euler's
half-line integral (DLMF 15.6.2_5) at `z = s/(1 + s)`. It converges for `Re s > −1`, and there the
formula holds with the principal branch of the Gauss function; the Gauss series itself converges
exactly when `Re s > −1/2`.

The special cases are `a = 1` (Laplace transforms) and `s = 0` (Mellin transforms). The Mellin
transform of `γ(b, ·)` needs `Re a < 0` and follows from Fubini's theorem applied to
`γ(b, x) = x^b ∫₀¹ t^{b−1} e^{−tx} dt`.

## Main results

* `Complex.integral_exp_neg_mul_mul_regularizedGamma_Ioi`: the Laplace transform of `P(b, ·)`
  (DLMF 8.14.1).
* `Complex.integral_exp_neg_mul_mul_upperIncompleteGamma_Ioi`: the Laplace transform of `Γ(b, ·)`
  for `a ≠ 0` and `b ≠ 0` (DLMF 8.14.2), with the limiting cases
  `Complex.integral_exp_neg_mul_mul_upperIncompleteGamma_zero_Ioi` at `b = 0` and
  `Complex.integral_upperIncompleteGamma_Ioi` at `a = 0`.
* `Complex.integral_cpow_mul_lowerIncompleteGamma_Ioi` and
  `Complex.integral_cpow_mul_upperIncompleteGamma_Ioi`: the Mellin transforms of `γ(b, ·)` and
  `Γ(b, ·)` (DLMF 8.14.3 and 8.14.4).
* `Complex.integral_cpow_mul_exp_neg_mul_mul_lowerIncompleteGamma_Ioi`: DLMF 8.14.5, and
  `Complex.integral_cpow_mul_exp_neg_mul_mul_regularizedGamma_Ioi`, its form for `P(b, ·)` without
  a condition on `b` alone.
* `Complex.integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi`: DLMF 8.14.6 for
  `Re s > −1`, and
  `Complex.integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi_eq_ordinaryHypergeometric`,
  its form with Mathlib's Gauss series for `Re s > −1/2`.

## References

* NIST Digital Library of Mathematical Functions, §8.14, <https://dlmf.nist.gov/8.14>.
* The formulas are also proved, by other routes, in B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/IncompleteGamma/IntegralTransforms.lean`.
-/

public section

open Set MeasureTheory Filter
open scoped Real

namespace Complex

variable {a b s : ℂ}

/-! ### The regularized and the lower incomplete Gamma function -/

/-- For `x > 0`, `x^{a−1} e^{−sx} P(b, x) = x^{a+b−1} e^{−(1+s)x} 𝐅(1; b + 1; x)`. -/
private theorem cpow_mul_exp_neg_mul_mul_regularizedGamma (a b s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * regularizedGamma b x =
      (x : ℂ) ^ (a + b - 1) * cexp (-((1 + s) * x)) * regularizedHGFun {1} {b + 1} (1 * x) := by
  rw [regularizedGamma_def, tricomiIncompleteGamma_def,
    show a + b - 1 = a - 1 + b by ring, cpow_add _ _ (ofReal_ne_zero.2 hx.ne'), one_mul,
    show -((1 + s) * x) = -(s * x) + -(x : ℂ) by ring, Complex.exp_add]
  ring

/-- `x ↦ x^{a−1} e^{−sx} P(b, x)` is integrable on `(0, ∞)` for `Re s > 0` and `Re (a + b) > 0`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_regularizedGamma_Ioi (hs : 0 < s.re)
    (hab : 0 < (a + b).re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * regularizedGamma b x)
      (Ioi 0) :=
  (integrableOn_congr_fun
    (fun _ hx => cpow_mul_exp_neg_mul_mul_regularizedGamma a b s hx) measurableSet_Ioi).2 <|
    integrableOn_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi (by simp) hab
      (by rw [add_re, one_re]; linarith) fun _ => by simpa using hs

/-- **The Laplace–Mellin transform of `P(b, ·)`**: for `Re s > 0` and `Re (a + b) > 0`,
`∫₀^∞ x^{a−1} e^{−sx} P(b, x) dx = Γ(a + b) (1 + s)^{−(a+b)} 𝐅(1, a + b; b + 1; 1/(1 + s))`,
where `𝐅` is the regularized Gauss function. There is no condition on `b` alone; DLMF 8.14.5,
`Complex.integral_cpow_mul_exp_neg_mul_mul_lowerIncompleteGamma_Ioi`, is this identity times
`Γ(b)`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_regularizedGamma_Ioi (hs : 0 < s.re)
    (hab : 0 < (a + b).re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * regularizedGamma b x =
      Gamma (a + b) * (1 + s) ^ (-(a + b)) *
        regularizedGaussHGFun 1 (a + b) (b + 1) (1 / (1 + s)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      fun _ hx => cpow_mul_exp_neg_mul_mul_regularizedGamma a b s hx,
    integral_cpow_mul_exp_neg_mul_mul_regularizedHGFun_Ioi (by simp) hab
      (by rw [add_re, one_re]; linarith) fun _ => by simpa using hs,
    regularizedGaussHGFun_eq_regularizedHGFun, Multiset.pair_comm,
    Multiset.insert_eq_cons]

/-- `x ↦ e^{−ax} P(b, x)` is integrable on `(0, ∞)` for `Re a > 0` and `Re b > −1`. -/
theorem integrableOn_exp_neg_mul_mul_regularizedGamma_Ioi (ha : 0 < a.re) (hb : -1 < b.re) :
    IntegrableOn (fun x : ℝ => cexp (-(a * x)) * regularizedGamma b x) (Ioi 0) := by
  simpa using integrableOn_cpow_mul_exp_neg_mul_mul_regularizedGamma_Ioi (a := 1) (b := b) ha
    (by rw [add_re, one_re]; linarith)

/-- **The Laplace transform of `P(b, ·)`** (DLMF 8.14.1): for `Re a > 0` and `Re b > −1`,
`∫₀^∞ e^{−ax} P(b, x) dx = (1 + a)^{−b} / a`. At `b = 0`, where `P(0, x) = 1`, this is `1 / a`. -/
theorem integral_exp_neg_mul_mul_regularizedGamma_Ioi (ha : 0 < a.re) (hb : -1 < b.re) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * regularizedGamma b x = (1 + a) ^ (-b) / a := by
  have hb1 : 0 < (1 + b).re := by rw [add_re, one_re]; linarith
  have ha0 : a ≠ 0 := ne_zero_of_re_pos ha
  have ha1 : 0 < (1 + a).re := by rw [add_re, one_re]; linarith
  have ha1' : 1 + a ≠ 0 := ne_zero_of_re_pos ha1
  have hz : ‖1 / (1 + a)‖ < 1 := by
    rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 ha1')]
    refine lt_of_lt_of_le ?_ (re_le_norm _)
    rw [add_re, one_re]
    linarith
  have h := integral_cpow_mul_exp_neg_mul_mul_regularizedGamma_Ioi (a := 1) (b := b) ha hb1
  simp only [sub_self, cpow_zero, one_mul] at h
  rw [h, add_comm b 1, regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma _ _ hz, cpow_neg_one,
    neg_add, cpow_add _ _ ha1', cpow_neg_one]
  have := Gamma_ne_zero_of_re_pos hb1
  have h1 : (1 : ℂ) - 1 / (1 + a) = a / (1 + a) := by
    rw [eq_div_iff ha1', sub_mul, one_div_mul_cancel ha1']
    ring
  rw [h1, inv_div]
  field_simp

/-- `x ↦ x^{a−1} e^{−sx} γ(b, x)` is integrable on `(0, ∞)` for `Re s > 0` and `Re (a + b) > 0`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_lowerIncompleteGamma_Ioi (hs : 0 < s.re)
    (hab : 0 < (a + b).re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * lowerIncompleteGamma b x)
      (Ioi 0) := by
  simpa only [IntegrableOn, lowerIncompleteGamma_def, mul_left_comm] using
    (integrableOn_cpow_mul_exp_neg_mul_mul_regularizedGamma_Ioi hs hab).const_mul (Gamma b)

/-- **The Laplace–Mellin transform of `γ(b, ·)`** (DLMF 8.14.5): for `Re s > 0`, `Re (a + b) > 0`
and `b ≠ −1, −2, …`,
`∫₀^∞ x^{a−1} e^{−sx} γ(b, x) dx = Γ(a + b) / (b (1 + s)^{a+b}) F(1, a + b; 1 + b; 1/(1 + s))`.
Here `1/(1 + s)` lies in the open unit disk. At `b = 0` both sides are `0`, as `Γ(0) = 0` and
`x / 0 = 0`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_lowerIncompleteGamma_Ioi (hs : 0 < s.re)
    (hab : 0 < (a + b).re) (hb : ∀ n : ℕ, b ≠ -(n + 1)) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * lowerIncompleteGamma b x =
      Gamma (a + b) / (b * (1 + s) ^ (a + b)) * ₂F₁ 1 (a + b) (1 + b) (1 / (1 + s)) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [lowerIncompleteGamma_def]
  have hb1 (j : ℕ) : 1 + b ≠ -j := fun h => hb j (by linear_combination h)
  simp only [lowerIncompleteGamma_def, mul_left_comm _ (Gamma b), integral_const_mul]
  rw [integral_cpow_mul_exp_neg_mul_mul_regularizedGamma_Ioi hs hab, add_comm b 1,
    ← Gamma_mul_regularizedGaussHGFun hb1, add_comm 1 b, Gamma_add_one b hb0, cpow_neg]
  field_simp

/-- For `x > 0` and `Re b > 0`, `x^{a−1} γ(b, x) = x^{a+b−1} ∫₀¹ t^{b−1} e^{−tx} dt`. -/
private theorem cpow_mul_lowerIncompleteGamma (a : ℂ) (hb : 0 < b.re) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (a - 1) * lowerIncompleteGamma b x =
      (x : ℂ) ^ (a + b - 1) * ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * cexp (-(t * x)) := by
  rw [lowerIncompleteGamma_eq_integral hb, intervalIntegral.integral_of_le zero_le_one,
    show a + b - 1 = a - 1 + b by ring, cpow_add _ _ (ofReal_ne_zero.2 hx.ne')]
  simp only [mul_comm (x : ℂ) _, mul_assoc]

/-- The weight `t^{b−1}` on `(0, 1]` satisfies the integrability condition for the rates `t` at the
exponent `a + b` when `Re a < 0`, since `t^{Re b−1} t^{−Re (a+b)} = t^{−Re a−1}`. -/
private theorem integrableOn_norm_cpow_mul_rpow_Ioc (ha : a.re < 0) (b : ℂ) :
    IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (b - 1)‖ * (t : ℂ).re ^ (-(a + b).re)) (Ioc 0 1) := by
  refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (r := -a.re - 1) (by linarith)))
  rw [norm_cpow_eq_rpow_re_of_pos ht.1, ofReal_re, ← Real.rpow_add ht.1]
  congr 1
  simp only [sub_re, one_re, add_re]
  ring

/-- `x ↦ x^{a−1} γ(b, x)` is integrable on `(0, ∞)` for `Re a < 0 < Re (a + b)`. -/
theorem integrableOn_cpow_mul_lowerIncompleteGamma_Ioi (ha : a.re < 0) (hab : 0 < (a + b).re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * lowerIncompleteGamma b x) (Ioi 0) := by
  have hb : 0 < b.re := by rw [add_re] at hab; linarith
  refine (integrableOn_congr_fun (fun _ hx => cpow_mul_lowerIncompleteGamma a hb hx)
    measurableSet_Ioi).2 (integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi hab
      measurable_ofReal.aestronglyMeasurable ?_ (integrableOn_norm_cpow_mul_rpow_Ioc ha b))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa using ht.1

/-- **The Mellin transform of `γ(b, ·)`** (DLMF 8.14.3): for `Re a < 0` and `Re (a + b) > 0`,
`∫₀^∞ x^{a−1} γ(b, x) dx = −Γ(a + b) / a`. -/
theorem integral_cpow_mul_lowerIncompleteGamma_Ioi (ha : a.re < 0) (hab : 0 < (a + b).re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * lowerIncompleteGamma b x = -Gamma (a + b) / a := by
  have hb : 0 < b.re := by rw [add_re] at hab; linarith
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ hx => cpow_mul_lowerIncompleteGamma a hb hx,
    integral_cpow_mul_integral_mul_exp_neg_mul_Ioi hab
      measurable_ofReal.aestronglyMeasurable ?_ (integrableOn_norm_cpow_mul_rpow_Ioc ha b)]
  swap
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa using ht.1
  have hI : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * (t : ℂ) ^ (-(a + b)) = -1 / a := by
    rw [setIntegral_congr_fun (g := fun t : ℝ => (t : ℂ) ^ (-a - 1)) measurableSet_Ioc
        fun t ht => ?_, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (by simpa using ha))]
    · simp [ha0, neg_div, div_neg]
    · dsimp only
      rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.1.ne')]
      congr 1
      ring
  rw [hI]
  ring

/-! ### The upper incomplete Gamma function -/

/-- For `x > 0`, `x^{a−1} e^{−sx} Γ(b, x) = x^{a+b−1} ∫₀^∞ (1 + v)^{b−1} e^{−(1+s+v)x} dv`. -/
private theorem cpow_mul_exp_neg_mul_mul_upperIncompleteGamma (a b s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * upperIncompleteGamma b x =
      (x : ℂ) ^ (a + b - 1) *
        ∫ v in Ioi (0 : ℝ), (1 + (v : ℂ)) ^ (b - 1) * cexp (-((1 + s + v) * x)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := kummerLaplace_zero_ofReal_eq_cpow_neg_mul_exp_mul_integral b hx
  rw [kummerLaplace_eq_integral_of_re_pos _ _ (by simpa using hx), cpow_neg] at h
  have hΓ : upperIncompleteGamma b x = (x : ℂ) ^ b * cexp (-x) *
      ∫ v in Ioi (0 : ℝ), cexp (-x * v) * (v : ℂ) ^ 0 * (1 + (v : ℂ)) ^ (b - 1) := by
    rw [h, upperIncompleteGamma_ofReal, Complex.exp_neg]
    have hxb : (x : ℂ) ^ b ≠ 0 := by simp [cpow_eq_zero_iff, hx0]
    field_simp
  rw [hΓ, show a + b - 1 = a - 1 + b by ring, cpow_add _ _ hx0, mul_assoc ((x : ℂ) ^ (a - 1)),
    mul_assoc ((x : ℂ) ^ (a - 1)), mul_left_comm (cexp _), mul_assoc ((x : ℂ) ^ b),
    ← integral_const_mul, ← integral_const_mul]
  congr 3 with v
  rw [show -((1 + s + v) * x) = -(s * x) + (-(x : ℂ) + -x * v) by ring, Complex.exp_add,
    Complex.exp_add]
  ring

/-- The half-line integrand of `𝐅(a + b, 1; 1 + a; s/(1 + s))`, for `Re s > −1`. -/
private theorem one_add_cpow_mul_one_add_add_cpow_neg (a b : ℂ) (hs : -1 < s.re) {v : ℝ}
    (hv : 0 < v) :
    (1 + (v : ℂ)) ^ (b - 1) * (1 + s + v) ^ (-(a + b)) =
      (1 + s) ^ (-(a + b)) * hypergeometricLoopInfinityRay (a + b) 1 (1 + a) (s / (1 + s)) v := by
  have h1 : 0 < (1 + s).re := by rw [add_re, one_re]; linarith
  have h10 : 1 + s ≠ 0 := ne_zero_of_re_pos h1
  have h2 : 0 < (1 + v / (1 + s)).re := by
    rw [add_re, one_re, div_eq_mul_inv, re_ofReal_mul, inv_re]
    positivity [normSq_pos.2 h10]
  have harg : (1 + s).arg + (1 + v / (1 + s)).arg ∈ Ioc (-π) π := by
    have e1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    have e2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  rw [hypergeometricLoopInfinityRay_def, sub_self, cpow_zero, one_mul,
    show 1 + s + v = (1 + s) * (1 + v / (1 + s)) by field_simp, mul_cpow harg,
    show 1 + (v : ℂ) - s / (1 + s) * v = 1 + v / (1 + s) by field_simp; ring,
    show a + b - (1 + a) = b - 1 by ring]
  ring

private theorem one_sub_div_one_add_eq_inv (hs : -1 < s.re) : 1 - s / (1 + s) = (1 + s)⁻¹ := by
  have h1 : 1 + s ≠ 0 := ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  field_simp
  ring

/-- For `Re s > −1` and `0 ≤ t ≤ 1`, the point `1 − z t` with `z = s/(1 + s)` is a convex
combination of `1` and `1 − z = (1 + s)⁻¹`, so it lies in the right half-plane. -/
private theorem re_one_sub_div_one_add_mul_pos (hs : -1 < s.re) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - s / (1 + s) * t).re := by
  have h1 : 0 < (1 + s).re := by rw [add_re, one_re]; linarith
  have h2 : 0 < ((1 + s)⁻¹).re := by
    rw [inv_re]
    exact div_pos h1 (normSq_pos.2 (ne_zero_of_re_pos h1))
  rw [show 1 - s / (1 + s) * t = ((1 - t : ℝ) : ℂ) + (t : ℂ) * (1 - s / (1 + s)) by
      push_cast; ring,
    one_sub_div_one_add_eq_inv hs, add_re, ofReal_re, re_ofReal_mul]
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (mul_pos h0 h2)

private theorem one_sub_div_one_add_mem_slitPlane (hs : -1 < s.re) :
    1 - s / (1 + s) ∈ slitPlane :=
  Or.inl (by simpa using re_one_sub_div_one_add_mul_pos hs (right_mem_Icc.2 zero_le_one))

/-- The weight `(1 + v)^{b−1}` on `(0, ∞)` satisfies the integrability condition for the rates
`1 + s + v` at the exponent `a + b` when `Re a > 0` and `Re s > −1`. -/
private theorem integrableOn_norm_one_add_cpow_mul_rpow_Ioi (hs : -1 < s.re) (ha : 0 < a.re)
    (b : ℂ) :
    IntegrableOn (fun v : ℝ => ‖(1 + (v : ℂ)) ^ (b - 1)‖ * (1 + s + v).re ^ (-(a + b).re))
      (Ioi 0) := by
  have hs' : -1 < (s.re : ℂ).re := by simpa using hs
  have h := ((integrableOn_Ioi_zero_hypergeometricLoopInfinityRay (a + b) (b := 1) (c := 1 + a)
    (by simp) (by simpa using ha) (one_sub_div_one_add_mem_slitPlane hs')).const_mul
      ((1 + (s.re : ℂ)) ^ (-(a + b)))).norm
  refine h.congr ((ae_restrict_iff' measurableSet_Ioi).2 <| Eventually.of_forall fun v hv => ?_)
  have hp : 0 < 1 + s.re + v := by linarith [mem_Ioi.1 hv]
  dsimp only
  rw [← one_add_cpow_mul_one_add_add_cpow_neg a b hs' hv, norm_mul,
    show (1 + (s.re : ℂ) + v) = ((1 + s.re + v : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hp]
  simp

private theorem ae_re_one_add_add_pos (hs : -1 < s.re) :
    ∀ᵐ v : ℝ ∂volume.restrict (Ioi 0), 0 < (1 + s + v).re := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  simp only [add_re, one_re, ofReal_re]
  linarith [mem_Ioi.1 hv]

/-- `x ↦ x^{a−1} e^{−sx} Γ(b, x)` is integrable on `(0, ∞)` for `Re s > −1`, `Re a > 0` and
`Re (a + b) > 0`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi (hs : -1 < s.re)
    (ha : 0 < a.re) (hab : 0 < (a + b).re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * upperIncompleteGamma b x)
      (Ioi 0) :=
  (integrableOn_congr_fun
    (fun _ hx => cpow_mul_exp_neg_mul_mul_upperIncompleteGamma a b s hx) measurableSet_Ioi).2 <|
    integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi hab
      (measurable_ofReal.const_add _).aestronglyMeasurable (ae_re_one_add_add_pos hs)
      (integrableOn_norm_one_add_cpow_mul_rpow_Ioi hs ha b)

/-- **The Laplace–Mellin transform of `Γ(b, ·)`** on the half-plane `Re s > −1`: for
`Re s > −1`, `Re a > 0` and `Re (a + b) > 0`,
`∫₀^∞ x^{a−1} e^{−sx} Γ(b, x) dx = Γ(a + b) / (a (1 + s)^{a+b}) F(1, a + b; 1 + a; s/(1 + s))`,
where `F` is the principal branch `Complex.gaussHypergeometric` on the cut plane. For
`Re s > −1/2` it is the sum of the Gauss series
(`Complex.integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi_eq_ordinaryHypergeometric`). -/
theorem integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi (hs : -1 < s.re)
    (ha : 0 < a.re) (hab : 0 < (a + b).re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * upperIncompleteGamma b x =
      Gamma (a + b) / (a * (1 + s) ^ (a + b)) *
        gaussHypergeometric 1 (a + b) (1 + a) (s / (1 + s)) := by
  have ha0 : a ≠ 0 := ne_zero_of_re_pos ha
  have hΓ := Gamma_ne_zero_of_re_pos ha
  rw [setIntegral_congr_fun measurableSet_Ioi
      fun _ hx => cpow_mul_exp_neg_mul_mul_upperIncompleteGamma a b s hx,
    integral_cpow_mul_integral_mul_exp_neg_mul_Ioi hab
      (measurable_ofReal.const_add _).aestronglyMeasurable (ae_re_one_add_add_pos hs)
      (integrableOn_norm_one_add_cpow_mul_rpow_Ioi hs ha b),
    setIntegral_congr_fun measurableSet_Ioi
      fun _ hv => one_add_cpow_mul_one_add_add_cpow_neg a b hs hv,
    integral_const_mul, gaussHypergeometric_def, regularizedGaussHypergeometric_comm,
    regularizedGaussHypergeometric_eq_eulerIntegral (one_sub_div_one_add_mem_slitPlane hs)
      (by simp) (by simpa using ha),
    eulerIntegral_eq_integral_Ioi, add_sub_cancel_left, Gamma_one, one_mul, add_comm 1 a,
    Gamma_add_one a ha0, cpow_neg]
  field_simp

/-- **The Laplace–Mellin transform of `Γ(b, ·)`** (DLMF 8.14.6): for `Re s > −1/2`, `Re a > 0` and
`Re (a + b) > 0`,
`∫₀^∞ x^{a−1} e^{−sx} Γ(b, x) dx = Γ(a + b) / (a (1 + s)^{a+b}) F(1, a + b; 1 + a; s/(1 + s))`.
Here `s/(1 + s)` lies in the open unit disk, which is equivalent to `Re s > −1/2`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi_eq_ordinaryHypergeometric
    (hs : -(1 / 2) < s.re) (ha : 0 < a.re) (hab : 0 < (a + b).re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * upperIncompleteGamma b x =
      Gamma (a + b) / (a * (1 + s) ^ (a + b)) * ₂F₁ 1 (a + b) (1 + a) (s / (1 + s)) := by
  have hs1 : 1 + s ≠ 0 := ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have hz : ‖s / (1 + s)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hs1),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
      normSq_apply]
    simp only [add_re, one_re, add_im, one_im]
    nlinarith
  rw [integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi (by linarith) ha hab,
    gaussHypergeometric_eq_ordinaryHypergeometric _ _
      (ne_neg_natCast_of_re_pos (by rw [add_re, one_re]; linarith)) hz]

/-- `x ↦ x^{a−1} Γ(b, x)` is integrable on `(0, ∞)` for `Re a > 0` and `Re (a + b) > 0`. -/
theorem integrableOn_cpow_mul_upperIncompleteGamma_Ioi (ha : 0 < a.re) (hab : 0 < (a + b).re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * upperIncompleteGamma b x) (Ioi 0) := by
  simpa using integrableOn_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi (s := 0)
    (by simp) ha hab

/-- **The Mellin transform of `Γ(b, ·)`** (DLMF 8.14.4): for `Re a > 0` and `Re (a + b) > 0`,
`∫₀^∞ x^{a−1} Γ(b, x) dx = Γ(a + b) / a`. -/
theorem integral_cpow_mul_upperIncompleteGamma_Ioi (ha : 0 < a.re) (hab : 0 < (a + b).re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * upperIncompleteGamma b x = Gamma (a + b) / a := by
  have h := integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi (s := 0) (by simp) ha hab
  rw [zero_div, gaussHypergeometric_zero _ _
    (ne_neg_natCast_of_re_pos (by rw [add_re, one_re]; linarith))] at h
  simpa using h

/-- `x ↦ e^{−ax} Γ(b, x)` is integrable on `(0, ∞)` for `Re a > −1` and `Re b > −1`. -/
theorem integrableOn_exp_neg_mul_mul_upperIncompleteGamma_Ioi (ha : -1 < a.re) (hb : -1 < b.re) :
    IntegrableOn (fun x : ℝ => cexp (-(a * x)) * upperIncompleteGamma b x) (Ioi 0) := by
  simpa using integrableOn_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi (a := 1) (b := b) ha
    (by simp) (by rw [add_re, one_re]; linarith)

/-- The Laplace transform of `Γ(b, ·)` as Euler's integral:
`∫₀^∞ e^{−ax} Γ(b, x) dx = Γ(b + 1) (1 + a)^{−(b+1)} ∫₀¹ (1 − z t)^{−(b+1)} dt` with
`z = a/(1 + a)`. -/
private theorem integral_exp_neg_mul_mul_upperIncompleteGamma_Ioi_eq_intervalIntegral
    (ha : -1 < a.re) (hb : -1 < b.re) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * upperIncompleteGamma b x =
      Gamma (b + 1) * (1 + a) ^ (-(b + 1)) *
        ∫ t in (0 : ℝ)..1, (1 - a / (1 + a) * t) ^ (-(b + 1)) := by
  have h := integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi (a := 1) (b := b) ha
    (by simp) (by rw [add_re, one_re]; linarith)
  have h2 : (1 : ℂ) + 1 - 1 = 1 := by ring
  have hΓ2 : Gamma (1 + 1) = 1 := by rw [Gamma_add_one 1 one_ne_zero, Gamma_one, mul_one]
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_comm,
    regularizedGaussHypergeometric_eq_eulerIntegral (one_sub_div_one_add_mem_slitPlane ha)
      (by simp) (by simp), eulerIntegral_def, h2, hΓ2] at h
  simp only [sub_self, cpow_zero, one_mul, Gamma_one, inv_one] at h
  rw [h, cpow_neg (1 + a), add_comm 1 b, div_eq_mul_inv]

/-- Fundamental theorem of calculus for a primitive `F` of `(1 − z t)^{−(b+1)}`, where
`z = a/(1 + a)` and `Re a > −1`. -/
private theorem integral_one_sub_div_one_add_mul_cpow (ha : -1 < a.re) (b : ℂ) {F : ℝ → ℂ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, 1 - a / (1 + a) * t ∈ slitPlane →
      HasDerivAt F ((1 - a / (1 + a) * t) ^ (-(b + 1))) t) :
    ∫ t in (0 : ℝ)..1, (1 - a / (1 + a) * t) ^ (-(b + 1)) = F 1 - F 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_)
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_)
  · rw [uIcc_of_le zero_le_one] at ht
    exact hF t ht (Or.inl (re_one_sub_div_one_add_mul_pos ha ht))
  · exact ContinuousOn.cpow_const (by fun_prop)
      fun t ht => Or.inl (re_one_sub_div_one_add_mul_pos ha ht)

private theorem hasDerivAt_one_sub_mul (z w : ℂ) : HasDerivAt (fun w => 1 - z * w) (-z) w := by
  simpa using ((hasDerivAt_id w).const_mul z).const_sub 1

/-- **The Laplace transform of `Γ(b, ·)`** (DLMF 8.14.2): for `Re a > −1`, `Re b > −1`, `a ≠ 0`
and `b ≠ 0`, `∫₀^∞ e^{−ax} Γ(b, x) dx = Γ(b) (1 − (1 + a)^{−b}) / a`. The limiting cases are
`Complex.integral_exp_neg_mul_mul_upperIncompleteGamma_zero_Ioi` (`b = 0`) and
`Complex.integral_upperIncompleteGamma_Ioi` (`a = 0`). -/
theorem integral_exp_neg_mul_mul_upperIncompleteGamma_Ioi (ha : -1 < a.re) (hb : -1 < b.re)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * upperIncompleteGamma b x =
      Gamma b * (1 - (1 + a) ^ (-b)) / a := by
  have h1 : 0 < (1 + a).re := by rw [add_re, one_re]; linarith
  have h10 : 1 + a ≠ 0 := ne_zero_of_re_pos h1
  have hpow : (1 + a) ^ b ≠ 0 := by simp [cpow_eq_zero_iff, h10]
  have hint := integral_one_sub_div_one_add_mul_cpow ha b
    (F := fun t => (1 - a / (1 + a) * t) ^ (-b) / (b * (a / (1 + a)))) fun t _ hts => by
      have h := (((hasDerivAt_one_sub_mul (a / (1 + a)) t).cpow_const (c := -b) hts).div_const
        (b * (a / (1 + a)))).comp_ofReal
      convert h using 1
      rw [neg_add, ← sub_eq_add_neg]
      field_simp
  rw [integral_exp_neg_mul_mul_upperIncompleteGamma_Ioi_eq_intervalIntegral ha hb, hint]
  simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, sub_zero, one_cpow]
  rw [one_sub_div_one_add_eq_inv ha, inv_cpow _ _ (slitPlane_arg_ne_pi (Or.inl h1)), cpow_neg,
    cpow_neg, inv_inv, cpow_add _ _ h10, cpow_one, Gamma_add_one b hb0]
  field_simp

/-- **The Laplace transform of `Γ(0, ·)`**, the case `b = 0` of DLMF 8.14.2: for `Re a > −1` and
`a ≠ 0`, `∫₀^∞ e^{−ax} Γ(0, x) dx = log(1 + a) / a`, with the principal logarithm. At `a = 0` the
integral is `1`, by `Complex.integral_upperIncompleteGamma_Ioi`. -/
theorem integral_exp_neg_mul_mul_upperIncompleteGamma_zero_Ioi (ha : -1 < a.re) (ha0 : a ≠ 0) :
    ∫ x in Ioi (0 : ℝ), cexp (-(a * x)) * upperIncompleteGamma 0 x = log (1 + a) / a := by
  have h1 : 0 < (1 + a).re := by rw [add_re, one_re]; linarith
  have h10 : 1 + a ≠ 0 := ne_zero_of_re_pos h1
  have hint := integral_one_sub_div_one_add_mul_cpow ha 0
    (F := fun t => -log (1 - a / (1 + a) * t) / (a / (1 + a))) fun t _ hts => by
      have h := (((hasDerivAt_one_sub_mul (a / (1 + a)) t).clog hts).neg.div_const
        (a / (1 + a))).comp_ofReal
      convert h using 1
      rw [zero_add, cpow_neg_one]
      field_simp
  rw [integral_exp_neg_mul_mul_upperIncompleteGamma_Ioi_eq_intervalIntegral ha (by simp), hint]
  simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, sub_zero, log_one, neg_zero, zero_div]
  rw [one_sub_div_one_add_eq_inv ha, log_inv _ (slitPlane_arg_ne_pi (Or.inl h1)), zero_add,
    Gamma_one, cpow_neg_one]
  field_simp

/-- `∫₀^∞ Γ(b, x) dx = Γ(b + 1)` for `Re b > −1`, the case `a = 0` of DLMF 8.14.2. -/
theorem integral_upperIncompleteGamma_Ioi (hb : -1 < b.re) :
    ∫ x in Ioi (0 : ℝ), upperIncompleteGamma b x = Gamma (b + 1) := by
  simpa [add_comm] using integral_cpow_mul_upperIncompleteGamma_Ioi (a := 1) (b := b) (by simp)
    (by rw [add_re, one_re]; linarith)

end Complex
