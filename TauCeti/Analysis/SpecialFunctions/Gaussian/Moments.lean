/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.MeasureTheory.Integral.Gamma

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# Gaussian moments

For a Gaussian kernel `exp (-b * x ^ 2)` on `(0, ∞)`, this file records the exact integrability
criterion and closed-form evaluations of the monomial moments
`∫ x in Ioi 0, x ^ k * exp (-b * x ^ 2)` for `k : ℕ`, specializing Mathlib's
`integral_rpow_mul_exp_neg_mul_rpow` to natural powers and simplifying even and odd orders to
elementary factorial expressions. Folding the real line onto `(0, ∞)` doubles the even moments,
which gives the even moments over the whole line.
The whole-line absolute real-power moments are also characterized and evaluated, and so is the cubic
moment over a finite interval.

## Main results

* `TauCeti.integral_Ioi_rpow_mul_exp_neg_div_sq` evaluates the Gaussian integral
  `∫ t in Ioi 0, t ^ (-(s + 3)) * exp (-b / t ^ 2)` for `-2 < s` and `0 < b`.
* `TauCeti.integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff`: `x ↦ x ^ k * exp (-b * x ^ 2)` is
  integrable on `(0, ∞)` if and only if `0 < b`.
* `TauCeti.integral_Ioi_pow_mul_exp_neg_mul_sq`: general evaluation
  `∫ x in Ioi 0, x ^ k * exp (-b * x ^ 2) = Γ((k + 1) / 2) / (2 * b ^ ((k + 1) / 2))` for `0 < b`.
* `TauCeti.integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq`: even-order half-line Gaussian moment
  `∫ x in Ioi 0, x ^ (2 * m) * exp (-b * x ^ 2)` equals
  `(2 * m)! * √(π / b) / (2 ^ (2 * m + 1) * m! * b ^ m)`, valid for all `b : ℝ`.
* `TauCeti.integral_Ioi_pow_two_mul_add_one_mul_exp_neg_mul_sq`: odd-order half-line Gaussian
  moment `∫ x in Ioi 0, x ^ (2 * m + 1) * exp (-b * x ^ 2) = m! / (2 * b ^ (m + 1))` for `0 < b`.
* `TauCeti.integral_pow_two_mul_mul_exp_neg_mul_sq`: even-order Gaussian moment over the whole
  line, `∫ x ^ (2 * m) * exp (-b * x ^ 2) dx = (2 * m)! * √(π / b) / (2 ^ (2 * m) * m! * b ^ m)`,
  valid for all `b : ℝ`.
* `TauCeti.integral_pow_two_mul_mul_exp_neg_sq_div_two`: the even moments of the standard
  Gaussian weight, `∫ x ^ (2 * m) * exp (-x ^ 2 / 2) dx = √(2π) (2m - 1)‼`.
* `TauCeti.integral_sq_mul_exp_neg_mul_sq`: the second moment
  `∫ x ^ 2 * exp (-b * x ^ 2) dx = √(π / b) / (2 * b)`, valid for all `b : ℝ`.
* `TauCeti.integral_pow_three_mul_exp_mul_sq`: the cubic moment over a finite interval,
  `∫ x in a..b, x ^ 3 * exp (c * x ^ 2)`, for every real `c ≠ 0`.
* `Polynomial.integrable_eval_mul_exp_neg_mul_sq`: for `0 < b`, every real or complex polynomial
  evaluated on the real line, times `exp (-b * x ^ 2)`, is integrable over the whole line.
* `Real.integrable_exp_neg_sub_sq_div_iff`: the translated Gaussian `y ↦ exp (-(x - y) ^ 2 / b)` is
  integrable over the whole line if and only if `0 < b`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat Polynomial

namespace TauCeti

/-- The scaled Gaussian Gamma integrand is integrable exactly when `-1 < q` and `0 < b`. -/
theorem integrable_abs_rpow_mul_exp_neg_mul_sq_iff {q b : ℝ} :
    Integrable (fun x : ℝ => |x| ^ q * Real.exp (-b * x ^ 2)) ↔ -1 < q ∧ 0 < b := by
  simpa only [Real.rpow_two, sq_abs] using
    (integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff (p := 2) (q := q) (b := b) two_pos)

/-- The two-sided Gamma integral with a scaled Gaussian exponential, when `-1 < q` and `0 < b`. -/
theorem integral_abs_rpow_mul_exp_neg_mul_sq {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    ∫ x : ℝ, |x| ^ q * Real.exp (-b * x ^ 2) =
      b ^ (-(q + 1) / 2) * Real.Gamma ((q + 1) / 2) := by
  have h := integral_abs_rpow_mul_exp_neg_mul_abs_rpow (p := 2) two_pos hq hb
  simpa only [Real.rpow_two, sq_abs, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_mul] using h

/-- The Gaussian moment in the reciprocal variable on the positive half-line. -/
theorem integral_Ioi_rpow_mul_exp_neg_div_sq {s b : ℝ} (hs : -2 < s) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(s + 3)) * Real.exp (-b / t ^ 2) =
      Real.Gamma (s / 2 + 1) / 2 * b ^ (-s / 2 - 1) := by
  rw [← integral_comp_rpow_Ioi _ (p := -1) (by norm_num)]
  calc
    _ = ∫ t in Ioi (0 : ℝ), t ^ (s + 1) * Real.exp (-b * t ^ (2 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t (ht : 0 < t)
      simp only [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one]
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg, ← mul_assoc, ← Real.rpow_add ht,
        div_eq_mul_inv, inv_pow, inv_inv, Real.rpow_two]
      rw [show (-1 : ℝ) - 1 + (s + 3) = s + 1 by ring]
    _ = _ := by
      rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
        (by linarith : -1 < s + 1) hb]
      rw [show -(s + 1 + 1) / 2 = -s / 2 - 1 by ring, show (s + 1 + 1) / 2 = s / 2 + 1 by ring]
      ring

/-- The monomial Gaussian weight `x ↦ x ^ k * exp (-b * x ^ 2)` is integrable on `(0, ∞)` if and
only if `0 < b`. -/
theorem integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff {b : ℝ} (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) (Ioi 0) ↔ 0 < b := by
  refine ⟨fun h => ?_, fun hb => ?_⟩
  · by_contra! hb
    have hmono : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) (Ioi 1) :=
      h.mono_set (Ioi_subset_Ioi zero_le_one)
    have hle : ∫⁻ _ : ℝ in Ioi (1 : ℝ), 1 ≤
        ∫⁻ x : ℝ in Ioi (1 : ℝ), ‖x ^ k * Real.exp (-b * x ^ 2)‖₊ := by
      refine setLIntegral_mono' measurableSet_Ioi fun x hx => ?_
      have hx1 : (1 : ℝ) ≤ x := (mem_Ioi.mp hx).le
      have hpow : (1 : ℝ) ≤ x ^ k := one_le_pow₀ hx1
      have hexp : (1 : ℝ) ≤ Real.exp (-b * x ^ 2) :=
        Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hb) (sq_nonneg x))
      have hprod : (1 : ℝ) ≤ x ^ k * Real.exp (-b * x ^ 2) :=
        one_le_mul_of_one_le_of_one_le hpow hexp
      exact_mod_cast (by
        rw [Real.norm_of_nonneg (by linarith)]
        exact hprod : (1 : ℝ) ≤ ‖x ^ k * Real.exp (-b * x ^ 2)‖)
    have hinf : ∫⁻ _ : ℝ in Ioi (1 : ℝ), (1 : ℝ≥0∞) = ⊤ := by
      simp [Real.volume_Ioi]
    exact (hinf ▸ hle.trans_lt hmono.2).ne rfl
  · exact (integrableOn_rpow_mul_exp_neg_mul_sq hb
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < k)).congr_fun
      (fun x _ => by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi

/-- Half-line monomial Gaussian moment in terms of `Real.Gamma`: for `0 < b` and `k : ℕ`,
`∫ x in Ioi 0, x ^ k * exp (-b * x ^ 2) = Γ((k + 1) / 2) / (2 * b ^ ((k + 1) / 2))`.
For `b < 0` and odd `k`, equality fails because the Bochner integral vanishes by
`MeasureTheory.integral_undef` while the right-hand side is nonzero (at `b = 0`, equality holds
only by `div_zero`). -/
theorem integral_Ioi_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-b * x ^ 2) =
      Real.Gamma (((k : ℝ) + 1) / 2) / (2 * b ^ (((k : ℝ) + 1) / 2)) := by
  have heq : ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-b * x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ (k : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [Real.rpow_natCast, Real.rpow_two]
  rw [heq, integral_rpow_mul_exp_neg_mul_rpow two_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hb,
    neg_div, Real.rpow_neg hb.le]
  ring

/-- Even-order half-line Gaussian moment in closed factorial form: for every `b : ℝ` and `m : ℕ`,
`∫ x in Ioi 0, x ^ (2 * m) * exp (-b * x ^ 2)` equals
`(2 * m)! * √(π / b) / (2 ^ (2 * m + 1) * m! * b ^ m)`.
For `b ≤ 0`, both sides vanish by `MeasureTheory.integral_undef` and
`Real.sqrt_eq_zero_of_nonpos`. -/
theorem integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq (b : ℝ) (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * m) * Real.exp (-b * x ^ 2) =
      ((2 * m)! : ℝ) * Real.sqrt (Real.pi / b) / (2 ^ (2 * m + 1) * (m ! : ℝ) * b ^ m) := by
  rcases le_or_gt b 0 with hb | hb
  · rw [integral_undef (mt (integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff (2 * m)).mp
      (not_lt.mpr hb)),
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hb),
      mul_zero, zero_div]
  · rw [integral_Ioi_pow_mul_exp_neg_mul_sq hb (2 * m)]
    have harg : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    have h4 : (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [harg, Real.Gamma_nat_add_half_eq_factorial, Real.rpow_add hb, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, h4, pow_succ]
    have hfact : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsqrt : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hfact, hsqrt, pow_ne_zero m hb.ne']

/-- Odd-order half-line Gaussian moment in closed factorial form: for `0 < b` and `m : ℕ`,
`∫ x in Ioi 0, x ^ (2 * m + 1) * exp (-b * x ^ 2) = m! / (2 * b ^ (m + 1))`.
For `b < 0`, equality fails because the Bochner integral vanishes by
`MeasureTheory.integral_undef` while the right-hand side is nonzero (at `b = 0`, equality holds
only by `div_zero`). -/
theorem integral_Ioi_pow_two_mul_add_one_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ (2 * m + 1) * Real.exp (-b * x ^ 2) =
      (m ! : ℝ) / (2 * b ^ (m + 1)) := by
  rw [integral_Ioi_pow_mul_exp_neg_mul_sq hb (2 * m + 1)]
  have harg : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast]

/-- Even-order Gaussian moment over the whole real line: for every `b : ℝ` and `m : ℕ`,
`∫ x ^ (2 * m) * exp (-b * x ^ 2) dx = (2 * m)! * √(π / b) / (2 ^ (2 * m) * m! * b ^ m)`, twice
the half-line moment `TauCeti.integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq`.
For `b ≤ 0`, both sides vanish by `MeasureTheory.integral_undef` and
`Real.sqrt_eq_zero_of_nonpos`. -/
theorem integral_pow_two_mul_mul_exp_neg_mul_sq (b : ℝ) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) * Real.exp (-b * x ^ 2) =
      ((2 * m)! : ℝ) * Real.sqrt (Real.pi / b) / (2 ^ (2 * m) * (m ! : ℝ) * b ^ m) := by
  have h := integral_comp_abs (f := fun x : ℝ => x ^ (2 * m) * Real.exp (-b * x ^ 2))
  simp only [(even_two_mul m).pow_abs, sq_abs] at h
  rw [h, integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq, pow_succ]
  ring

/-- The second moment of the Gaussian weight `exp (-b * x ^ 2)` over the whole real line, for every
`b : ℝ`: the case `m = 1` of `TauCeti.integral_pow_two_mul_mul_exp_neg_mul_sq`. For `b ≤ 0` both
sides vanish. -/
theorem integral_sq_mul_exp_neg_mul_sq (b : ℝ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have h := integral_pow_two_mul_mul_exp_neg_mul_sq b 1
  simp only [mul_one, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one,
    pow_one] at h
  rw [h]
  ring

/-- The even moments of the standard Gaussian weight:
`∫ x ^ (2 * m) * exp (-x ^ 2 / 2) dx = √(2π) (2m - 1)‼`, so that `(2m - 1)‼` is the `2m`-th moment
of the standard normal law. -/
theorem integral_pow_two_mul_mul_exp_neg_sq_div_two (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) * Real.exp (-x ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * ((2 * m - 1)‼ : ℝ) := by
  have hx : (fun x : ℝ ↦ x ^ (2 * m) * Real.exp (-x ^ 2 / 2)) =
      fun x ↦ x ^ (2 * m) * Real.exp (-(1 / 2) * x ^ 2) := by
    ext x
    ring_nf
  rw [hx, integral_pow_two_mul_mul_exp_neg_mul_sq, Nat.factorial_two_mul_eq_mul_doubleFactorial,
    div_div_eq_mul_div, mul_comm Real.pi 2]
  have hfact : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast
  field_simp
  rw [pow_mul, ← mul_pow]
  norm_num

/-- The cubic Gaussian moment over a finite interval, for a rate `c ≠ 0` of either sign:
`∫ x in a..b, x ^ 3 * exp (c * x ^ 2)` is the increment of
`(c * x ^ 2 - 1) * exp (c * x ^ 2) / (2 * c ^ 2)` from `a` to `b`. -/
theorem integral_pow_three_mul_exp_mul_sq {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, x ^ 3 * Real.exp (c * x ^ 2) =
      ((c * b ^ 2 - 1) * Real.exp (c * b ^ 2) - (c * a ^ 2 - 1) * Real.exp (c * a ^ 2)) /
        (2 * c ^ 2) := by
  have hd (x : ℝ) : HasDerivAt (fun x => (c * x ^ 2 - 1) * Real.exp (c * x ^ 2) / (2 * c ^ 2))
      (x ^ 3 * Real.exp (c * x ^ 2)) x := by
    have h1 : HasDerivAt (fun x : ℝ => c * x ^ 2) (c * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul c
    refine (((h1.sub_const 1).mul h1.exp).div_const (2 * c ^ 2)).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sub_div]

/-- Gaussian moments with a shifted logarithm converge even when the logarithm has a
singularity inside the interval of integration. -/
theorem integrableOn_Ioi_pow_mul_exp_neg_sq_mul_log_add (x : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2) * Real.log (t + x)) (Ioi 0) := by
  have ha : 0 ≤ |x| + 1 := by positivity
  rw [← Ioc_union_Ioi_eq_Ioi ha]
  refine IntegrableOn.union ?_ ?_
  · have h : IntervalIntegrable (fun t ↦ Real.log (t + x)) volume 0 (|x| + 1) := by
      simpa only [sub_self, add_sub_cancel_right] using
        (intervalIntegral.intervalIntegrable_log' (a := x) (b := |x| + 1 + x)).comp_add_right x
    exact (h.continuousOn_mul (g := fun t ↦ t ^ n * Real.exp (-t ^ 2)) (by fun_prop)).1
  · have h : IntegrableOn (fun t : ℝ ↦ t ^ (n + 1) * Real.exp (-t ^ 2)) (Ioi 0) := by
      simpa using (integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff (n + 1)).2 one_pos
    refine ((h.mono_set (Ioi_subset_Ioi ha)).const_mul 2).mono' (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_))
    have ht' := mem_Ioi.1 ht
    have ht₀ := ha.trans_lt ht'
    have htx : 1 ≤ t + x := by linarith [neg_abs_le x]
    have hl : Real.log (t + x) ≤ 2 * t := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le htx), le_abs_self x]
    have := Real.log_nonneg htx
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_
    ring

open Complex in
/-- The Gaussian divided by any natural power of a slit-plane translate is integrable on
the positive half-line. -/
theorem integrableOn_Ioi_cexp_neg_sq_div_add_pow {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2) / (t + z) ^ n) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2)) (Ioi 0) := by
    simpa [ofReal_exp] using
      ((integrable_exp_neg_mul_sq one_pos).ofReal (𝕜 := ℂ)).integrableOn (s := Ioi 0)
  have h := integrableOn_mul_ofReal_add_cpow_of_re_le
    (g := fun t ↦ cexp (-(t : ℂ) ^ 2)) (s₁ := 0) (s₂ := -(n : ℂ)) hz hz
    (by simp) (μ := volume) (by simpa using hg)
  simpa only [cpow_neg, cpow_natCast, div_eq_mul_inv] using h

open scoped Real in
/-- The complex Gaussian integral over the positive real axis. -/
theorem integral_cexp_neg_sq_Ioi :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2) = √π / 2 := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  have h' := congrArg ((↑) : ℝ → ℂ) h
  rw [← integral_complex_ofReal] at h'
  push_cast at h'
  exact h'

end TauCeti

namespace Polynomial

/-- Every polynomial over `ℝ` or `ℂ`, evaluated on the real line and multiplied by the Gaussian
weight `exp (-b * x ^ 2)` with `0 < b`, is integrable over the whole line. -/
theorem integrable_eval_mul_exp_neg_mul_sq {𝕜 : Type*} [RCLike 𝕜] (q : 𝕜[X]) {b : ℝ}
    (hb : 0 < b) : Integrable fun x : ℝ => q.eval (x : 𝕜) * (Real.exp (-b * x ^ 2) : 𝕜) := by
  simp_rw [eval_eq_sum, sum_def, Finset.sum_mul]
  refine integrable_finsetSum _ fun k _ => ?_
  simp_rw [mul_assoc, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
  refine (Integrable.ofReal ?_).const_mul _
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hb (s := k) (by linarith [Nat.cast_nonneg (α := ℝ) k])

end Polynomial

namespace Real

/-- The translated Gaussian `y ↦ exp (-(x - y) ^ 2 / b)` is integrable over the whole line if and
only if `0 < b`. -/
theorem integrable_exp_neg_sub_sq_div_iff (x : ℝ) {b : ℝ} :
    Integrable (fun y : ℝ ↦ Real.exp (-(x - y) ^ 2 / b)) ↔ 0 < b := by
  rw [← inv_pos, ← integrable_exp_neg_mul_sq_iff,
    ← integrable_comp_sub_left (fun y : ℝ ↦ Real.exp (-b⁻¹ * y ^ 2)) x]
  simp only [neg_mul, mul_neg, div_eq_inv_mul]

end Real

end
