/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mellin integrals of rational kernels on the positive half-line

Euler's second beta integral and the Gamma reflection formula evaluate the Mellin integrals
of the kernels `1 / (x + a)` and `1 / (x ^ 2 + t ^ 2)`. Subtracting terms with the same
endpoint asymptotics gives convergent integrals over a wider range of exponents.
At exponent one the compensated kernels have logarithmic primitives.

## Main results

* `TauCeti.integral_rpow_div_add` and `TauCeti.integrableOn_rpow_div_add` — the Mellin
  transform and integrability of `x ^ (s - 1) / (x + a)` for `0 < s < 1` and `0 < a`;
* `TauCeti.integral_rpow_neg_div_add` and `TauCeti.integrableOn_rpow_neg_div_add` — the same
  integral indexed by the exponent of the Stieltjes kernel,
  `∫ x in Ioi 0, x ^ (-s) / (x + a) = π / sin (π s) * a ^ (-s)`;
* `TauCeti.integral_rpow_neg_mul_div_one_add_mul` and
  `TauCeti.integrableOn_rpow_neg_mul_div_one_add_mul` give the corresponding formulas for the
  kernel `x / (1 + t * x)` at every scale `x ≥ 0`;
* `TauCeti.integral_rpow_div_one_add_sq` and `TauCeti.integral_rpow_div_sq_add_sq` — the Mellin
  transform `∫ y in Ioi 0, y ^ (s - 1) / (y ^ 2 + t ^ 2) = |t| ^ (s - 2) * π / (2 sin (π s / 2))`
  for `0 < s < 2` (and every real `t`, both sides being `0` at `t = 0`), by Euler's reflection
  formula, with
  `TauCeti.integrableOn_rpow_div_sq_add_sq` for its integrability;
* `TauCeti.integral_rpow_mul_div_sq_add_sq_sub_inv`,
  `TauCeti.integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq`, and
  `TauCeti.integral_mul_div_sq_add_sq_sub_div_one_add_sq` — the power-weighted integrals of the
  rational functions `y / (y ^ 2 + t ^ 2) - y⁻¹` and `t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)`,
  reduced to the Mellin transform above; at exponent one the second has the logarithmic value
  `-(t log |t|)`;
* `TauCeti.integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq` and
  `TauCeti.integral_mul_inv_add_sub_inv_add_div_one_add_sq` — the Mellin integrals of the rational
  sine-compensated Laplace transform `(x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)`, with a power formula
  for `a = 0` or `0 < α < 2` with `α ≠ 1`, and the logarithmic value `a * log a` at exponent one.
-/

public section

namespace TauCeti

open Filter MeasureTheory Set

variable {s : ℝ}

/-- The Mellin transform of a positive linear denominator. -/
theorem integral_rpow_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a) =
      a ^ (s - 1) * (Real.pi / Real.sin (Real.pi * s)) := by
  have hbase : ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (1 + x) = Real.pi / Real.sin (Real.pi * s) := by
    have h := integral_rpow_mul_one_add_rpow hs (by linarith : 0 < 1 - s)
    simpa [ProbabilityTheory.beta, Real.Gamma_mul_Gamma_one_sub, Real.rpow_neg_one,
      div_eq_mul_inv] using h
  have h := integral_comp_mul_left_Ioi (fun x : ℝ ↦ x ^ (s - 1) / (x + a)) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  calc
    _ = ∫ x in Ioi (0 : ℝ), a ^ (s - 1) * (x ^ (s - 1) / (1 + x)) := by
      rw [← mul_inv_cancel_left₀ ha.ne' (∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a)),
        ← h, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [Real.mul_rpow ha.le hx.le]
      field_simp
      ring
    _ = _ := by rw [integral_const_mul, hbase]

/-- Integrability of the Mellin kernel with a positive linear denominator. -/
theorem integrableOn_rpow_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (x + a)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rpow_div_add s a hs hs1 ha]
  have : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  positivity

/-- The real Stieltjes transform of `x ^ (-s)`: for `0 < s < 1` and `0 < a`,
`∫ x in Ioi 0, x ^ (-s) / (x + a) = π / sin (π s) * a ^ (-s)`. This is
`TauCeti.integral_rpow_div_add` at the exponent `1 - s`. -/
theorem integral_rpow_neg_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ (-s) / (x + a) =
      Real.pi / Real.sin (Real.pi * s) * a ^ (-s) := by
  have h := integral_rpow_div_add (1 - s) a (by linarith) (by linarith) ha
  rwa [sub_sub_cancel_left, show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring,
    Real.sin_pi_sub, mul_comm] at h

/-- Integrability of `x ↦ x ^ (-s) / (x + a)` on `(0, ∞)`, for `0 < s < 1` and `0 < a`. -/
theorem integrableOn_rpow_neg_div_add (s a : ℝ) (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-s) / (x + a)) (Ioi 0) := by
  simpa only [sub_sub_cancel_left] using
    integrableOn_rpow_div_add (1 - s) a (by linarith) (by linarith) ha

/-- **The Mellin transform of `x / (1 + t x)` in `t`.** For `0 < s < 1` and `x ≥ 0`,
`∫ t in Ioi 0, t ^ (-s) * (x / (1 + t x)) = π / sin (π s) * x ^ s`. For `x > 0` this is
`TauCeti.integral_rpow_neg_div_add` at the point `x⁻¹`, since
`x / (1 + t x) = 1 / (t + x⁻¹)`; unlike that form, the integrand is continuous in `x` up to `x = 0`,
where both sides vanish. -/
theorem integral_rpow_neg_mul_div_one_add_mul (s x : ℝ) (hs : 0 < s) (hs1 : s < 1) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), t ^ (-s) * (x / (1 + t * x)) =
      Real.pi / Real.sin (Real.pi * s) * x ^ s := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow hs.ne']
  calc
    _ = ∫ t in Ioi (0 : ℝ), t ^ (-s) / (t + x⁻¹) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      field_simp
      ring
    _ = _ := by
      rw [integral_rpow_neg_div_add s x⁻¹ hs hs1 (inv_pos.2 hx), Real.inv_rpow hx.le,
        Real.rpow_neg hx.le, inv_inv]

/-- Integrability of `t ↦ t ^ (-s) * (x / (1 + t x))` on `(0, ∞)`, for `0 < s < 1` and
`x ≥ 0`. -/
theorem integrableOn_rpow_neg_mul_div_one_add_mul (s x : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 ≤ x) : IntegrableOn (fun t : ℝ ↦ t ^ (-s) * (x / (1 + t * x))) (Ioi 0) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  refine (integrableOn_rpow_neg_div_add s x⁻¹ hs hs1 (inv_pos.2 hx)).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  field_simp
  ring

/-- **The Mellin transform of `1 / (1 + y ^ 2)`.** For `0 < s < 2`,
`∫ y in Ioi 0, y ^ (s - 1) / (1 + y ^ 2) = π / (2 * sin (π * s / 2))`. This is the radial
second beta integral at `r = 2`, evaluated by Euler's reflection formula. -/
theorem integral_rpow_div_one_add_sq (hs : 0 < s) (hs2 : s < 2) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (1 + y ^ 2) = Real.pi / (2 * Real.sin (Real.pi * s / 2)) := by
  have h := integral_rpow_mul_one_add_sq_rpow (r := 2) hs hs2
  rw [ProbabilityTheory.beta, show s / 2 + (2 - s) / 2 = 1 by ring, Real.Gamma_one, div_one,
    show (2 - s) / 2 = 1 - s / 2 by ring, Real.Gamma_mul_Gamma_one_sub,
    show Real.pi * (s / 2) = Real.pi * s / 2 by ring] at h
  rw [mul_comm 2, ← div_div, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]

/-- **The rescaled Mellin transform of `1 / (1 + y ^ 2)`.** For `0 < s < 2` and every real `t`,
`∫ y in Ioi 0, y ^ (s - 1) / (y ^ 2 + t ^ 2) = |t| ^ (s - 2) * π / (2 * sin (π * s / 2))`.
For `t = 0` both sides vanish: the integrand `y ^ (s - 3)` is not integrable at `0`, and
`0 ^ (s - 2) = 0` because `s ≠ 2`. -/
theorem integral_rpow_div_sq_add_sq (hs : 0 < s) (hs2 : s < 2) (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (y ^ 2 + t ^ 2) =
      |t| ^ (s - 2) * (Real.pi / (2 * Real.sin (Real.pi * s / 2))) := by
  by_cases ht : t = 0
  · subst ht
    rw [abs_zero, Real.zero_rpow (by linarith), zero_mul]
    calc
      _ = ∫ y in Ioi (0 : ℝ), y ^ (s - 3) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        -- Expose subtraction of exponents so `Real.rpow_sub` turns the power into a quotient.
        rw [show s - 3 = (s - 1) - 2 by ring, Real.rpow_sub hy (s - 1) 2, Real.rpow_two]
        simp
      _ = 0 := setIntegral_Ioi_zero_rpow (s - 3)
  have ht' : 0 < |t| := abs_pos.mpr ht
  have h := integral_comp_mul_left_Ioi (fun y : ℝ ↦ y ^ (s - 1) / (y ^ 2 + t ^ 2)) 0 ht'
  rw [mul_zero, smul_eq_mul] at h
  rw [← integral_rpow_div_one_add_sq hs hs2, ← integral_const_mul,
    ← mul_inv_cancel_left₀ ht'.ne' (∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (y ^ 2 + t ^ 2)), ← h,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have e : |t| ^ (s - 2) = |t| ^ (s - 1) / |t| := by
    rw [show s - 2 = (s - 1) - 1 by ring, Real.rpow_sub_one ht'.ne']
  rw [Real.mul_rpow ht'.le hy.le, e, ← sq_abs t, mul_pow]
  field_simp
  ring

/-- For `0 < s < 2` and `t ≠ 0`, the integrand `y ^ (s - 1) / (y ^ 2 + t ^ 2)` is integrable on
the positive half-line. -/
theorem integrableOn_rpow_div_sq_add_sq (hs : 0 < s) (hs2 : s < 2) {t : ℝ} (ht : t ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ y ^ (s - 1) / (y ^ 2 + t ^ 2)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_div_sq_add_sq hs hs2 t]
  have : 0 < Real.sin (Real.pi * s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  positivity

/-- For `0 < s < 2`,
`∫ y in Ioi 0, y ^ s * (y / (y ^ 2 + t ^ 2) - y⁻¹) = -|t| ^ s * π / (2 * sin (π * s / 2))`. -/
theorem integral_rpow_mul_div_sq_add_sq_sub_inv (hs : 0 < s) (hs2 : s < 2) (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ s * (y / (y ^ 2 + t ^ 2) - y⁻¹) =
      -|t| ^ s * (Real.pi / (2 * Real.sin (Real.pi * s / 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [abs_zero, Real.zero_rpow hs.ne', neg_zero, zero_mul,
      setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun y (hy : 0 < y) ↦ by
        simp only
        field_simp
        ring]
    exact integral_zero _ _
  have ht' := abs_pos.mpr ht
  calc
    _ = ∫ y in Ioi (0 : ℝ), (-t ^ 2) * (y ^ (s - 1) / (y ^ 2 + t ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [Real.rpow_sub_one hy.ne']
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, integral_rpow_div_sq_add_sq hs hs2 t, ← sq_abs t,
        Real.rpow_sub ht', Real.rpow_two]
      field_simp

/-- The case `1 < s` of `integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq`: both terms are Mellin
transforms at exponent `s - 1`. -/
private theorem integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq_of_one_lt (hs3 : s < 3)
    (hs1 : 1 < s) {t : ℝ} (ht : t ≠ 0) :
    ∫ y in Ioi (0 : ℝ), y ^ s * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
      (t * |t| ^ (s - 1) - t) * (Real.pi / (2 * Real.cos (Real.pi * s / 2))) := by
  have h0 : 0 < s - 1 := by linarith
  have h2 : s - 1 < 2 := by linarith
  have ht' := abs_pos.mpr ht
  have hsin : Real.sin (Real.pi * (s - 1) / 2) = -Real.cos (Real.pi * s / 2) := by
    rw [show Real.pi * (s - 1) / 2 = Real.pi * s / 2 - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two]
  calc
    _ = ∫ y in Ioi (0 : ℝ), (t * (y ^ (s - 1 - 1) / (y ^ 2 + 1 ^ 2)) -
          t ^ 3 * (y ^ (s - 1 - 1) / (y ^ 2 + t ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have hpow : y ^ s = y ^ (s - 1 - 1) * y ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hy]
        congr 1
        push_cast
        ring
      rw [hpow, one_pow, add_comm (y ^ 2) 1]
      field_simp
      ring
    _ = _ := by
      rw [integral_sub ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul t)
        ((integrableOn_rpow_div_sq_add_sq h0 h2 ht).const_mul _),
        integral_const_mul, integral_const_mul, integral_rpow_div_sq_add_sq h0 h2 1,
        integral_rpow_div_sq_add_sq h0 h2 t, abs_one, Real.one_rpow, hsin]
      have key : t ^ 3 * |t| ^ (s - 1 - 2) = t * |t| ^ (s - 1) := by
        rw [show t ^ 3 = t * |t| ^ 2 by rw [sq_abs]; ring, Real.rpow_sub ht' (s - 1),
          Real.rpow_two]
        field_simp
      linear_combination (Real.pi / (2 * Real.cos (Real.pi * s / 2))) * key

/-- For `-1 < s < 3` with `s ≠ 1`,
`∫ y in Ioi 0, y ^ s * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
  (t * |t| ^ (s - 1) - t) * π / (2 * cos (π * s / 2))`. -/
theorem integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq (hs : -1 < s) (hs3 : s < 3)
    (hs1 : s ≠ 1) (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ s * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
      (t * |t| ^ (s - 1) - t) * (Real.pi / (2 * Real.cos (Real.pi * s / 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases hs1.lt_or_gt with hs1 | hs1
  · -- Below one, both terms are Mellin transforms at exponent `s + 1`.
    have h0 : 0 < s + 1 := by linarith
    have h2 : s + 1 < 2 := by linarith
    have hsin : Real.sin (Real.pi * (s + 1) / 2) = Real.cos (Real.pi * s / 2) := by
      rw [show Real.pi * (s + 1) / 2 = Real.pi * s / 2 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    calc
      _ = ∫ y in Ioi (0 : ℝ), (t * (y ^ (s + 1 - 1) / (y ^ 2 + t ^ 2)) -
            t * (y ^ (s + 1 - 1) / (y ^ 2 + 1 ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [add_sub_cancel_right, one_pow, add_comm (y ^ 2) 1]
        ring
      _ = _ := by
        rw [integral_sub ((integrableOn_rpow_div_sq_add_sq h0 h2 ht).const_mul t)
          ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul t),
          integral_const_mul, integral_const_mul, integral_rpow_div_sq_add_sq h0 h2 t,
          integral_rpow_div_sq_add_sq h0 h2 1, abs_one, Real.one_rpow, hsin,
          show s + 1 - 2 = s - 1 by ring]
        ring
  · exact integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq_of_one_lt hs3 hs1 ht

open Topology in
/-- The exponent-one case, which has an elementary logarithmic primitive:
`∫ y in Ioi 0, y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) = -(t * log |t|)`. -/
theorem integral_mul_div_sq_add_sq_sub_div_one_add_sq (t : ℝ) :
    ∫ y in Ioi (0 : ℝ), y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) = -(t * Real.log |t|) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  let F : ℝ → ℝ := fun y ↦ t / 2 * (Real.log (y ^ 2 + t ^ 2) - Real.log (1 + y ^ 2))
  have hpos (y : ℝ) : y ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hpos' (y : ℝ) : 1 + y ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    refine (continuousAt_const.mul (ContinuousAt.sub ?_ ?_)).continuousWithinAt
    · exact (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2 + t ^ 2).continuousAt.log (hpos 0)
    · exact (by fun_prop : Continuous fun y : ℝ ↦ 1 + y ^ 2).continuousAt.log (hpos' 0)
  have hderiv (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2))) y := by
    have h1 := ((hasDerivAt_pow 2 y).add_const (t ^ 2)).log (hpos y)
    have h2 := ((hasDerivAt_pow 2 y).const_add 1).log (hpos' y)
    convert (h1.sub h2).const_mul (t / 2) using 1
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (t / 2 * 0)) := by
    have h1 : Tendsto (fun y : ℝ ↦ 1 + y ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ (1 : ℝ) (tendsto_pow_atTop (α := ℝ) two_ne_zero)
    have h2 : Tendsto (fun y : ℝ ↦ 1 + (t ^ 2 - 1) / (1 + y ^ 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop h1).const_add (1 : ℝ)
    have h3 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).const_mul (t / 2)
    rw [Real.log_one] at h3
    refine h3.congr fun y ↦ ?_
    simp only [Function.comp_apply, F]
    rw [← Real.log_div (hpos y) (hpos' y)]
    congr 2
    field_simp
    ring
  -- The integrand `t (1 - t ^ 2) y / ((y ^ 2 + t ^ 2) (1 + y ^ 2))` has constant sign.
  have hform (y : ℝ) : y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)) =
      t * (1 - t ^ 2) * (y / ((y ^ 2 + t ^ 2) * (1 + y ^ 2))) := by
    field_simp [hpos y, hpos' y]
    ring
  have hint : IntegrableOn (fun y ↦ y * (t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2))) (Ioi 0) := by
    rcases le_total 0 (t * (1 - t ^ 2)) with hc | hc
    · refine integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun y (hy : 0 < y) ↦ ?_) hlim
      rw [hform]
      exact mul_nonneg hc (by positivity)
    · refine integrableOn_Ioi_deriv_of_nonpos hcont hderiv (fun y (hy : 0 < y) ↦ ?_) hlim
      rw [hform]
      exact mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp only [F]
  rw [zero_pow two_ne_zero, zero_add, add_zero, Real.log_one, sub_zero, ← sq_abs,
    Real.log_pow]
  push_cast
  ring

open Real in
/-- For `1 < α < 2` and `0 < a`, the Mellin integral
`∫₀^∞ x ^ α ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) dx` is
`-a ^ α π / sin (π α) + a π / (2 cos (π α / 2))`. -/
private theorem integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq_of_one_lt {α a : ℝ}
    (h1 : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ α * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) =
      -a ^ α * (π / sin (π * α)) + a * (π / (2 * cos (π * α / 2))) := by
  -- The linear tail cancels, and both remaining terms are Mellin transforms at exponent `α - 1`.
  have h0 : 0 < α - 1 := by linarith
  have h2 : α - 1 < 2 := by linarith
  have hsin : sin (π * (α - 1) / 2) = -cos (π * α / 2) := by
    have he : π * (α - 1) / 2 = π * α / 2 - π / 2 := by ring
    rw [he, sin_sub_pi_div_two]
  have hsin' : sin (π * (α - 1)) = -sin (π * α) := by
    have he : π * (α - 1) = π * α - π := by ring
    rw [he, sin_sub_pi]
  -- Splitting off `y ^ 2` from `y ^ α`, for `y = x` and for `y = a`.
  have hp {y : ℝ} (hy : 0 < y) : y ^ α = y ^ (α - 1 - 1) * y ^ 2 :=
    calc y ^ α = y ^ (α - 1 - 1 + (2 : ℕ)) := by congr 1; push_cast; ring
      _ = _ := rpow_add_natCast hy.ne' _ _
  calc
    _ = ∫ x in Ioi (0 : ℝ), a ^ 2 * (x ^ (α - 1 - 1) / (x + a)) -
        a * (x ^ (α - 1 - 1) / (x ^ 2 + 1 ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [hp hx, one_pow]
      field_simp
      ring
    _ = _ := by
      rw [integral_sub ((integrableOn_rpow_div_add (α - 1) a h0 (by linarith) ha).const_mul _)
        ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul a),
        integral_const_mul, integral_const_mul,
        integral_rpow_div_add (α - 1) a h0 (by linarith) ha,
        integral_rpow_div_sq_add_sq h0 h2 1, abs_one, one_rpow, hsin, hsin', hp ha]
      ring

open Real in
/-- The Mellin integral of the rational sine-compensated Laplace transform, for `a = 0` or for
`0 < α < 2` away from exponent one. The cancellations at zero and infinity permit every
`0 < α < 2`. At `a = 0` both sides are `0` for every `α`. -/
theorem integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq {α a : ℝ}
    (hα : a = 0 ∨ 0 < α ∧ α < 2 ∧ α ≠ 1) (ha : 0 ≤ a) :
    ∫ x in Ioi (0 : ℝ), x ^ α * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) =
      -a ^ α * (π / sin (π * α)) + a * (π / (2 * cos (π * α / 2))) := by
  rcases ha.eq_or_lt with rfl | ha
  · -- The integrand vanishes; at `α = 0` the right side is `0` because `sin 0 = 0`.
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    · simp [zero_rpow hα0]
  obtain ⟨hα, hα2, hα1⟩ := hα.resolve_left ha.ne'
  rcases hα1.lt_or_gt with h1 | h1
  · -- Below one, the two separate Mellin integrals converge.
    have h0 : 0 < α + 1 := by linarith
    have h2 : α + 1 < 2 := by linarith
    have hsin : sin (π * (α + 1) / 2) = cos (π * α / 2) := by
      have he : π * (α + 1) / 2 = π * α / 2 + π / 2 := by ring
      rw [he, sin_add_pi_div_two]
    calc
      _ = ∫ x in Ioi (0 : ℝ), -a * (x ^ (α - 1) / (x + a)) +
          a * (x ^ (α + 1 - 1) / (x ^ 2 + 1 ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        rw [rpow_sub_one hx.ne', add_sub_cancel_right, one_pow]
        field_simp
        ring
      _ = _ := by
        rw [integral_add ((integrableOn_rpow_div_add α a hα h1 ha).const_mul (-a))
          ((integrableOn_rpow_div_sq_add_sq h0 h2 one_ne_zero).const_mul a),
          integral_const_mul, integral_const_mul, integral_rpow_div_add α a hα h1 ha,
          integral_rpow_div_sq_add_sq h0 h2 1, abs_one, one_rpow, hsin,
          rpow_sub_one ha.ne']
        field_simp
  · exact integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq_of_one_lt h1 hα2 ha

open Real in
/-- The derivative of the compensated logarithmic primitive is bounded in absolute value by
a constant multiple of the integrable Cauchy kernel on the positive half-line. -/
private theorem integrableOn_mul_inv_add_sub_inv_add_div_one_add_sq {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2))) (Ioi 0) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hb := (integrableOn_rpow_div_sq_add_sq (s := 1) (by norm_num) (by norm_num)
    one_ne_zero).const_mul ((a + a⁻¹) * a)
  refine hb.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hf : x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) =
      a / (1 + x ^ 2) * ((a * x - 1) / (x + a)) := by field_simp; ring
  rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < a / (1 + x ^ 2))]
  have hle : |(a * x - 1) / (x + a)| ≤ a + a⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < x + a), div_le_iff₀ (by positivity)]
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith [sq_nonneg a, mul_nonneg ha.le hx.le]
  calc
    _ ≤ a / (1 + x ^ 2) * (a + a⁻¹) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by simp; ring

open Real Topology in
/-- At exponent one, the rational compensated Laplace integral is logarithmic. -/
theorem integral_mul_inv_add_sub_inv_add_div_one_add_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi (0 : ℝ), x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)) = a * log a := by
  have hint := integrableOn_mul_inv_add_sub_inv_add_div_one_add_sq ha
  rcases ha.eq_or_lt with rfl | ha
  · simp
  -- This logarithmic primitive has a finite limit at both ends of the half-line.
  let F : ℝ → ℝ := fun x ↦ a / 2 * log (1 + x ^ 2) - a * log (x + a)
  have hpos (x : ℝ) : 1 + x ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := positivity)
  have hderiv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (x * ((x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2))) x := by
    have hx : 0 < x := hx
    have h1 := ((hasDerivAt_pow 2 x).const_add 1).log (hpos x)
    have h2 := ((hasDerivAt_id x).add_const a).log (by positivity : x + a ≠ 0)
    convert! (h1.const_mul (a / 2)).sub (h2.const_mul a) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  -- Combine the logarithms into a ratio tending to one; their separate limits diverge.
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hratio : Tendsto (fun x : ℝ ↦ (1 + x⁻¹ ^ 2) / (1 + a * x⁻¹) ^ 2)
        atTop (𝓝 1) := by
      simpa only [Pi.div_def, zero_pow two_ne_zero, add_zero, mul_zero, one_pow, div_one]
        using ((tendsto_inv_atTop_zero.pow 2).const_add 1).div
        ((tendsto_inv_atTop_zero.const_mul a).const_add 1 |>.pow 2) (by norm_num)
    have hlog := ((continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (a / 2)
    simp only [log_one, mul_zero] at hlog
    apply hlog.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    have hxa : x + a ≠ 0 := by positivity
    have hr : (1 + x⁻¹ ^ 2) / (1 + a * x⁻¹) ^ 2 = (1 + x ^ 2) / (x + a) ^ 2 := by
      field_simp
      ring
    simp only [Function.comp_apply]
    rw [hr, log_div (hpos x) (pow_ne_zero 2 hxa), log_pow]
    dsimp [F]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  simp [F]

end TauCeti
