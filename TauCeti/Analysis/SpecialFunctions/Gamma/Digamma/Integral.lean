/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.IntegralRepresentations
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Exp.Substitution
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.NumberTheory.Harmonic.GammaDeriv

/-!
# Integrals for the digamma function and Euler's constant

For `Re z > 0` the digamma function `ψ = Complex.digamma` has the classical integral
representations (DLMF 5.9.12–5.9.14 and 5.9.16)

```text
ψ(z) + γ = ∫₀^∞ (e^{−t} − e^{−zt})/(1 − e^{−t}) dt = ∫₀¹ (1 − t^{z−1})/(1 − t) dt,
ψ(z)     = log z + ∫₀^∞ (1/t − 1/(1 − e^{−t})) e^{−tz} dt,
ψ(z)     = ∫₀^∞ (e^{−t}/t − e^{−zt}/(1 − e^{−t})) dt                  (Gauss),
ψ(z)     = ∫₀^∞ (e^{−t} − (1 + t)^{−z}) dt/t                         (Dirichlet),
```

and Euler's constant is `γ = ∫₀^∞ (e^{−t}/(1 − e^{−t}) − e^{−t}/t) dt` (DLMF 5.9.18). Every
integral converges absolutely; each formula comes with the integrability of its integrand.

All of them are transforms of Gauss' integral `ψ(z) + γ = ∫_{x > 1} (x⁻¹ − x^{−z})/(x − 1) dx`
(`Complex.digamma_add_eulerMascheroniConstant_eq_integral`). The substitutions `x = e^t`, then
`r = e^{−t}`, give the first line, and `x = 1 + t` gives Dirichlet's integral once `γ` is written as
`∫₀^∞ (1/(1 + t) − e^{−t}) dt/t`
(`TauCeti.eulerMascheroniConstant_eq_integral_one_div_one_add_sub_exp_neg_div`). For the second and
third lines, the integrand of the first is the Frullani integrand `(e^{−t} − e^{−zt})/t`, whose
integral is `log z` (`Complex.integral_Ioi_inv_mul_exp_neg_mul_sub`), plus `e^{−t} − e^{−zt}` times
the kernel `1/(1 − e^{−t}) − 1/t`. With `K` the Laplace transform of the kernel this reads
`ψ(z) + γ = log z + K(1) − K(z)`. The kernel takes values in `[0, 1]`, so `|K(x)| ≤ 1/x` for real
`x > 0`; since also `ψ(x) − log x → 0`, letting `x → ∞` gives `K(1) = γ`.

## Main results

* `Complex.digamma_add_eulerMascheroniConstant_eq_integral_exp_neg`,
  `Complex.digamma_add_eulerMascheroniConstant_eq_intervalIntegral`: the two forms of DLMF 5.9.16.
* `TauCeti.eulerMascheroniConstant_eq_integral_exp_neg_div_one_sub_exp_neg_sub_exp_neg_div`:
  `γ = ∫₀^∞ (e^{−t}/(1 − e^{−t}) − e^{−t}/t) dt`, the last integral of DLMF 5.9.18.
* `Complex.digamma_eq_log_add_integral`: DLMF 5.9.13.
* `Complex.digamma_eq_integral`: Gauss' integral, DLMF 5.9.12.
* `Complex.digamma_eq_integral_one_add`: Dirichlet's integral, DLMF 5.9.14.

## References

* NIST *Digital Library of Mathematical Functions*, §5.9(i), <https://dlmf.nist.gov/5.9>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 1.6.1.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (3.11).
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §12.3.
-/

public section

open Filter MeasureTheory Set Topology

namespace Complex

/-! ### The forms of Gauss' integral with `ψ + γ` -/

/-- Under `x = e^t`, the integrand of Gauss' integral over `x > 1` becomes
`(e^{−t} − e^{−zt})/(1 − e^{−t})`. -/
private theorem exp_smul_inv_sub_cpow_neg_div_sub_one (z : ℂ) (t : ℝ) :
    Real.exp t • (((Real.exp t : ℂ)⁻¹ - (Real.exp t : ℂ) ^ (-z)) / ((Real.exp t : ℂ) - 1)) =
      (Real.exp (-t) - exp (-z * t)) / (1 - Real.exp (-t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h1 : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have h2 : (Real.exp t : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero, ← ofReal_one, Ne, ofReal_inj]
    exact (Real.exp_eq_one_iff t).not.2 ht
  rw [real_smul, TauCeti.ofReal_exp_cpow, Real.exp_neg, ofReal_inv,
    show (t : ℂ) * -z = -z * t by ring]
  field_simp

/-- Under `r = e^{−t}`, the integrand `(1 − r^{z−1})/(1 − r)` over `0 < r < 1` becomes
`(e^{−t} − e^{−zt})/(1 − e^{−t})`. -/
private theorem exp_neg_smul_one_sub_cpow_div_one_sub (z : ℂ) (t : ℝ) :
    Real.exp (-t) • ((1 - ((Real.exp (-t) : ℝ) : ℂ) ^ (z - 1)) / (1 - (Real.exp (-t) : ℂ))) =
      (Real.exp (-t) - exp (-z * t)) / (1 - Real.exp (-t)) := by
  rw [real_smul, TauCeti.ofReal_exp_cpow, ← mul_div_assoc, mul_sub, mul_one, ofReal_exp,
    ← exp_add]
  congr 3
  push_cast
  ring

/-- The integrand `(e^{−t} − e^{−zt})/(1 − e^{−t})` of DLMF 5.9.16 is integrable on `(0, ∞)` for
`Re z > 0`. -/
theorem integrableOn_exp_neg_sub_exp_neg_mul_div {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - exp (-z * t)) / (1 - Real.exp (-t))) (Ioi 0) := by
  have h := (integrableOn_comp_exp_Ioi
    (fun x : ℝ ↦ ((x : ℂ)⁻¹ - (x : ℂ) ^ (-z)) / ((x : ℂ) - 1)) 0).2
    (by rw [Real.exp_zero]; exact integrableOn_inv_sub_cpow_neg_div_sub_one hz)
  exact h.congr_fun (fun t _ ↦ exp_smul_inv_sub_cpow_neg_div_sub_one z t) measurableSet_Ioi

/-- **DLMF 5.9.16**, exponential form: for `Re z > 0`,
`ψ(z) + γ = ∫₀^∞ (e^{−t} − e^{−zt})/(1 − e^{−t}) dt`. -/
theorem digamma_add_eulerMascheroniConstant_eq_integral_exp_neg {z : ℂ} (hz : 0 < z.re) :
    digamma z + Real.eulerMascheroniConstant =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - exp (-z * t)) / (1 - Real.exp (-t)) := by
  have h := integral_comp_exp_Ioi
    (fun x : ℝ ↦ ((x : ℂ)⁻¹ - (x : ℂ) ^ (-z)) / ((x : ℂ) - 1)) 0
  rw [Real.exp_zero] at h
  rw [digamma_add_eulerMascheroniConstant_eq_integral hz, ← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    exp_smul_inv_sub_cpow_neg_div_sub_one z t

/-- The integrand `(1 − t^{z−1})/(1 − t)` of DLMF 5.9.16 is integrable on `[0, 1]` for
`Re z > 0`. -/
theorem intervalIntegrable_one_sub_cpow_div_one_sub {z : ℂ} (hz : 0 < z.re) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - (t : ℂ) ^ (z - 1)) / (1 - t)) volume 0 1 := by
  have h := (TauCeti.integrableOn_comp_exp_neg_Ioi
    (fun r : ℝ ↦ (1 - (r : ℂ) ^ (z - 1)) / (1 - r)) 0).1
    ((integrableOn_exp_neg_sub_exp_neg_mul_div hz).congr_fun
      (fun t _ ↦ (exp_neg_smul_one_sub_cpow_div_one_sub z t).symm) measurableSet_Ioi)
  rw [neg_zero, Real.exp_zero] at h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact h

/-- **DLMF 5.9.16**: for `Re z > 0`, `ψ(z) + γ = ∫₀¹ (1 − t^{z−1})/(1 − t) dt`. -/
theorem digamma_add_eulerMascheroniConstant_eq_intervalIntegral {z : ℂ} (hz : 0 < z.re) :
    digamma z + Real.eulerMascheroniConstant =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ (z - 1)) / (1 - t) := by
  have h := TauCeti.integral_comp_exp_neg_Ioi
    (fun r : ℝ ↦ (1 - (r : ℂ) ^ (z - 1)) / (1 - r)) 0
  rw [neg_zero, Real.exp_zero] at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← h,
    digamma_add_eulerMascheroniConstant_eq_integral_exp_neg hz]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    (exp_neg_smul_one_sub_cpow_div_one_sub z t).symm

/-! ### The kernel `1/t − 1/(1 − e^{−t})` -/

/-- The kernel satisfies `|1/t − 1/(1 − e^{−t})| ≤ 1`; for `t ≠ 0` its values lie in `[−1, 0]`, and
at `t = 0` it is `0`. -/
private theorem abs_one_div_sub_one_div_one_sub_exp_neg_le (t : ℝ) :
    |1 / t - 1 / (1 - Real.exp (-t))| ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hd : 0 < t * (1 - Real.exp (-t)) := by
    rcases ht.lt_or_gt with ht | ht
    · exact mul_pos_of_neg_of_neg ht (sub_neg.2 (Real.one_lt_exp_iff.2 (neg_pos.2 ht)))
    · exact mul_pos ht (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)))
  have h₁ := Real.add_one_le_exp (-t)
  have h₂ : (t + 1) * Real.exp (-t) ≤ 1 := by
    calc (t + 1) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [abs_le, div_sub_div _ _ ht (right_ne_zero_of_mul hd.ne'), le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith

/-- The integrand `(1/t − 1/(1 − e^{−t})) e^{−tz}` is at most `e^{−t Re z}` in norm. -/
private theorem norm_one_div_sub_one_div_one_sub_exp_neg_mul_exp_le (z : ℂ) (t : ℝ) :
    ‖((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * z)‖ ≤ Real.exp (-z.re * t) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp]
  calc _ ≤ 1 * Real.exp (-t * z).re := by
        gcongr
        exact abs_one_div_sub_one_div_one_sub_exp_neg_le t
    _ = Real.exp (-z.re * t) := by
        rw [one_mul]
        congr 1
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        ring

/-- The integrand `(1/t − 1/(1 − e^{−t})) e^{−tz}` of DLMF 5.9.13 is integrable on `(0, ∞)` for
`Re z > 0`. -/
theorem integrableOn_one_div_sub_one_div_one_sub_exp_neg_mul_exp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * z))
      (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hz)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  exact Eventually.of_forall (norm_one_div_sub_one_div_one_sub_exp_neg_mul_exp_le z)

/-- For real `x > 0` the Laplace transform of the kernel is at most `1/x` in norm. -/
private theorem norm_integral_one_div_sub_one_div_one_sub_exp_neg_mul_exp_le {x : ℝ}
    (hx : 0 < x) :
    ‖∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * x)‖ ≤ x⁻¹ := by
  have hb := norm_integral_le_of_norm_le
    (f := fun t : ℝ ↦ ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * x))
    (exp_neg_integrableOn_Ioi 0 hx) (Eventually.of_forall fun t ↦ by
      simpa only [ofReal_re] using norm_one_div_sub_one_div_one_sub_exp_neg_mul_exp_le (x : ℂ) t)
  rwa [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq,
    one_div] at hb

/-! ### Euler's constant, DLMF 5.9.13 and Gauss' integral -/

/-- The integrand of DLMF 5.9.16 splits as the Frullani integrand plus `e^{−t} − e^{−zt}` times the
kernel `1/(1 − e^{−t}) − 1/t`. -/
private theorem exp_neg_sub_exp_neg_mul_div_eq (z : ℂ) (t : ℝ) :
    (Real.exp (-t) - exp (-z * t)) / (1 - Real.exp (-t)) =
      (t : ℂ)⁻¹ * (exp (-(1 * t)) - exp (-(z * t))) -
        ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * 1) +
        ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * z) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h1 : (1 : ℂ) - Real.exp (-t) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
    exact Ne.symm ((Real.exp_eq_one_iff (-t)).not.2 (neg_ne_zero.2 ht))
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  rw [ofReal_exp, ofReal_neg] at h1 ⊢
  push_cast
  field_simp
  ring

/-- For `Re z > 0`, `ψ(z) + γ = log z − L(1) + L(z)`, where
`L(w) = ∫₀^∞ (1/t − 1/(1 − e^{−t})) e^{−tw} dt`. -/
private theorem digamma_add_eulerMascheroniConstant_eq_log_sub_add {z : ℂ} (hz : 0 < z.re) :
    digamma z + Real.eulerMascheroniConstant = log z -
      (∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * 1)) +
      ∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * z) := by
  have hF := integrableOn_inv_mul_exp_neg_mul_sub (a := 1) (by simp) hz
  have hK₁ := integrableOn_one_div_sub_one_div_one_sub_exp_neg_mul_exp (z := 1) (by simp)
  have hK := integrableOn_one_div_sub_one_div_one_sub_exp_neg_mul_exp hz
  rw [digamma_add_eulerMascheroniConstant_eq_integral_exp_neg hz,
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ exp_neg_sub_exp_neg_mul_div_eq z t,
    integral_add (f := fun t : ℝ ↦ (t : ℂ)⁻¹ * (exp (-(1 * t)) - exp (-(z * t))) -
      ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * 1)) (hF.sub hK₁) hK,
    integral_sub hF hK₁, integral_Ioi_inv_mul_exp_neg_mul_sub
      (by simp) hz, log_one, sub_zero]

/-- The Laplace transform of the kernel at `1` is `−γ`. -/
private theorem integral_one_div_sub_one_div_one_sub_exp_neg_mul_exp_one :
    ∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * 1) =
      -Real.eulerMascheroniConstant := by
  -- `C + γ = (log x − ψ(x)) + L(x)` for every `x > 0`, and the right side tends to `0`
  set C := ∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * 1)
  have hlim : Tendsto (fun x : ℝ ↦ (log (x : ℂ) - digamma x) +
      ∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
    filter_upwards [eventually_gt_atTop 0] with x hx
    calc _ ≤ ‖log (x : ℂ) - digamma x‖ + ‖∫ t in Ioi (0 : ℝ),
          ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * x)‖ := norm_add_le _ _
      _ ≤ x⁻¹ + x⁻¹ := by
          gcongr
          · rw [norm_sub_rev]
            exact norm_digamma_ofReal_sub_log_le hx
          · exact norm_integral_one_div_sub_one_div_one_sub_exp_neg_mul_exp_le hx
      _ = 2 * x⁻¹ := by ring
  have hconst : Tendsto (fun x : ℝ ↦ (log (x : ℂ) - digamma x) +
      ∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * x))
      atTop (𝓝 (C + Real.eulerMascheroniConstant)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h := digamma_add_eulerMascheroniConstant_eq_log_sub_add (z := x) (by simpa using hx)
    linear_combination h
  linear_combination tendsto_nhds_unique hconst hlim

end Complex

namespace TauCeti

/-- **Euler's constant as a Laplace-type integral** (DLMF 5.9.18):
`γ = ∫₀^∞ (e^{−t}/(1 − e^{−t}) − e^{−t}/t) dt`. -/
theorem eulerMascheroniConstant_eq_integral_exp_neg_div_one_sub_exp_neg_sub_exp_neg_div :
    Real.eulerMascheroniConstant =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) / (1 - Real.exp (-t)) - Real.exp (-t) / t) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← neg_neg (Real.eulerMascheroniConstant : ℂ),
    ← Complex.integral_one_div_sub_one_div_one_sub_exp_neg_mul_exp_one, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  push_cast
  ring

end TauCeti

namespace Complex

/-- **DLMF 5.9.13**: for `Re z > 0`, `ψ(z) = log z + ∫₀^∞ (1/t − 1/(1 − e^{−t})) e^{−tz} dt`. -/
theorem digamma_eq_log_add_integral {z : ℂ} (hz : 0 < z.re) :
    digamma z = log z +
      ∫ t in Ioi (0 : ℝ), ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * z) := by
  linear_combination digamma_add_eulerMascheroniConstant_eq_log_sub_add hz -
    integral_one_div_sub_one_div_one_sub_exp_neg_mul_exp_one

/-- Gauss' integrand is the integrand of DLMF 5.9.16 plus `e^{−t}` times the kernel
`1/t − 1/(1 − e^{−t})`. -/
private theorem exp_neg_div_sub_exp_neg_mul_div_eq (z : ℂ) (t : ℝ) :
    Real.exp (-t) / t - exp (-z * t) / (1 - Real.exp (-t)) =
      (Real.exp (-t) - exp (-z * t)) / (1 - Real.exp (-t)) +
        ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) * exp (-t * 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h1 : (1 : ℂ) - Real.exp (-t) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
    exact Ne.symm ((Real.exp_eq_one_iff (-t)).not.2 (neg_ne_zero.2 ht))
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  rw [ofReal_exp, ofReal_neg] at h1 ⊢
  push_cast
  field_simp
  ring

/-- Gauss' integrand `e^{−t}/t − e^{−zt}/(1 − e^{−t})` is integrable on `(0, ∞)` for `Re z > 0`;
neither of its two terms is integrable near `0`. -/
theorem integrableOn_exp_neg_div_sub_exp_neg_mul_div {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t - exp (-z * t) / (1 - Real.exp (-t)))
      (Ioi 0) :=
  ((integrableOn_exp_neg_sub_exp_neg_mul_div hz).add
    (integrableOn_one_div_sub_one_div_one_sub_exp_neg_mul_exp (z := 1) (by simp))).congr_fun
    (fun t _ ↦ (exp_neg_div_sub_exp_neg_mul_div_eq z t).symm) measurableSet_Ioi

/-- **Gauss' integral for digamma** (DLMF 5.9.12): for `Re z > 0`,
`ψ(z) = ∫₀^∞ (e^{−t}/t − e^{−zt}/(1 − e^{−t})) dt`. -/
theorem digamma_eq_integral {z : ℂ} (hz : 0 < z.re) :
    digamma z = ∫ t in Ioi (0 : ℝ), (Real.exp (-t) / t - exp (-z * t) / (1 - Real.exp (-t))) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ exp_neg_div_sub_exp_neg_mul_div_eq z t,
    integral_add (integrableOn_exp_neg_sub_exp_neg_mul_div hz)
      (integrableOn_one_div_sub_one_div_one_sub_exp_neg_mul_exp (z := 1) (by simp)),
    ← digamma_add_eulerMascheroniConstant_eq_integral_exp_neg hz,
    integral_one_div_sub_one_div_one_sub_exp_neg_mul_exp_one]
  ring

/-! ### Dirichlet's integral -/

/-- Under `x = 1 + t`, Gauss' integrand over `x > 1` becomes `((1 + t)⁻¹ − (1 + t)^{−z})/t`. -/
private theorem inv_sub_cpow_neg_div_sub_one_add_one (z : ℂ) (t : ℝ) :
    ((((t + 1 : ℝ) : ℂ))⁻¹ - ((t + 1 : ℝ) : ℂ) ^ (-z)) / (((t + 1 : ℝ) : ℂ) - 1) =
      ((1 + t : ℂ)⁻¹ - (1 + t : ℂ) ^ (-z)) / t := by
  push_cast
  rw [add_sub_cancel_right, add_comm (t : ℂ) 1]

private theorem integrableOn_inv_one_add_sub_cpow_neg_div {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((1 + t : ℂ)⁻¹ - (1 + t : ℂ) ^ (-z)) / t) (Ioi 0) := by
  have h := (TauCeti.integrableOn_Ioi_comp_add_right_iff (a := 0) (c := 1)
    (f := fun x : ℝ ↦ ((x : ℂ)⁻¹ - (x : ℂ) ^ (-z)) / ((x : ℂ) - 1))).2
    (by rw [zero_add]; exact integrableOn_inv_sub_cpow_neg_div_sub_one hz)
  exact h.congr_fun (fun t _ ↦ inv_sub_cpow_neg_div_sub_one_add_one z t) measurableSet_Ioi

/-- Gauss' integral after `x = 1 + t`: `ψ(z) + γ = ∫₀^∞ ((1 + t)⁻¹ − (1 + t)^{−z})/t dt`. -/
private theorem digamma_add_eulerMascheroniConstant_eq_integral_inv_one_add {z : ℂ}
    (hz : 0 < z.re) :
    digamma z + Real.eulerMascheroniConstant =
      ∫ t in Ioi (0 : ℝ), ((1 + t : ℂ)⁻¹ - (1 + t : ℂ) ^ (-z)) / t := by
  have h := TauCeti.integral_comp_add_right_Ioi
    (fun x : ℝ ↦ ((x : ℂ)⁻¹ - (x : ℂ) ^ (-z)) / ((x : ℂ) - 1)) 0 1
  rw [zero_add] at h
  rw [digamma_add_eulerMascheroniConstant_eq_integral hz, ← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    inv_sub_cpow_neg_div_sub_one_add_one z t

/-- Dirichlet's integrand is the shifted Gauss integrand minus that of
`TauCeti.eulerMascheroniConstant_eq_integral_one_div_one_add_sub_exp_neg_div`. -/
private theorem exp_neg_sub_one_add_cpow_neg_div_eq (z : ℂ) (t : ℝ) :
    (Real.exp (-t) - (1 + t : ℂ) ^ (-z)) / t =
      ((1 + t : ℂ)⁻¹ - (1 + t : ℂ) ^ (-z)) / t -
        (((1 / (1 + t) - Real.exp (-t)) / t : ℝ) : ℂ) := by
  push_cast
  ring

/-- Dirichlet's integrand `(e^{−t} − (1 + t)^{−z})/t` is integrable on `(0, ∞)` for `Re z > 0`. -/
theorem integrableOn_exp_neg_sub_one_add_cpow_neg_div {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - (1 + t : ℂ) ^ (-z)) / t) (Ioi 0) :=
  ((integrableOn_inv_one_add_sub_cpow_neg_div hz).sub
    (TauCeti.integrableOn_one_div_one_add_sub_exp_neg_div.ofReal (𝕜 := ℂ))).congr_fun
    (fun t _ ↦ (exp_neg_sub_one_add_cpow_neg_div_eq z t).symm) measurableSet_Ioi

/-- **Dirichlet's integral for digamma** (DLMF 5.9.14): for `Re z > 0`,
`ψ(z) = ∫₀^∞ (e^{−t} − (1 + t)^{−z}) dt/t`. -/
theorem digamma_eq_integral_one_add {z : ℂ} (hz : 0 < z.re) :
    digamma z = ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - (1 + t : ℂ) ^ (-z)) / t := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ exp_neg_sub_one_add_cpow_neg_div_eq z t,
    integral_sub (g := fun t : ℝ ↦ (((1 / (1 + t) - Real.exp (-t)) / t : ℝ) : ℂ))
      (integrableOn_inv_one_add_sub_cpow_neg_div hz)
      (TauCeti.integrableOn_one_div_one_add_sub_exp_neg_div.ofReal (𝕜 := ℂ)),
    integral_complex_ofReal,
    ← TauCeti.eulerMascheroniConstant_eq_integral_one_div_one_add_sub_exp_neg_div,
    ← digamma_add_eulerMascheroniConstant_eq_integral_inv_one_add hz]
  ring

end Complex
