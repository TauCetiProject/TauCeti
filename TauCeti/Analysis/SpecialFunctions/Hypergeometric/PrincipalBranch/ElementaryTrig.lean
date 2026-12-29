/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.AddSqrt
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Elementary
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# Trigonometric closed forms of the principal Gauss hypergeometric function

This file evaluates `F(a, b; c; w)`, the principal branch `Complex.gaussHypergeometric`, at
`w = −z²`, `w = sin² z` and `w = −tan² z` (DLMF 15.4.8 and 15.4.10–15.4.16). Powers and square
roots are principal. For every `a`, on the domain `1 + z² ∈ slitPlane`, the plane cut along
`i (−∞, −1] ∪ i [1, ∞)`, and with `s = √(1 + z²)`:

* `F(−a, a; 1/2; −z²) = ((s + z)^{2a} + (s − z)^{2a})/2` (15.4.11);
* `F(a, 1 − a; 1/2; −z²) = ((s + z)^{2a − 1} + (s − z)^{2a − 1})/(2 s)` (15.4.13);
* `(2 − 4a) z F(a, 1 − a; 3/2; −z²) = (s + z)^{1 − 2a} − (s − z)^{1 − 2a}` (15.4.15);

and, on the strip `|Re z| < π/2`:

* `F(a, 1/2 + a; 1/2; −tan² z) = cos^{2a} z cos (2 a z)` (15.4.8);
* `(1 − 2 a) sin z F(a, 1/2 + a; 3/2; −tan² z) = cos^{2a} z sin ((1 − 2 a) z)` (15.4.10);
* `F(−a, a; 1/2; sin² z) = cos (2 a z)` (15.4.12);
* `F(a, 1 − a; 1/2; sin² z) = cos ((2 a − 1) z) / cos z` (15.4.14);
* `(2 a − 1) sin z F(a, 1 − a; 3/2; sin² z) = sin ((2 a − 1) z)` (15.4.16).

DLMF states the trigonometric forms on disks about `0`; the strip contains these disks. The
identities with a factor in front of `F` hold for all `a` and all `z` of the domain. The quotient
forms are stated where the factor is nonzero. At `z = 0` the value is `F = 1`
(`Complex.gaussHypergeometric_zero`). At `a = 1/2` the factored forms say `0 = 0`; there 15.4.15 is
replaced by 15.4.5 (`Complex.mul_gaussHypergeometric_one_half_one_half_three_halves_neg_sq`),
15.4.16 by `sin z F(1/2, 1/2; 3/2; sin² z) = z`, and 15.4.10 by `tan z F(1/2, 1; 3/2; −tan² z) = z`.

The identities at `−z²` follow from 15.4.7 and 15.4.9 at the argument `z²/(1 + z²)` by the
transformations of Pfaff and Euler. The substitutions `z ↦ i sin z` in these, and `z ↦ i tan z` in
15.4.7 and 15.4.9, give the trigonometric forms.

## Main results

* `Complex.gaussHypergeometric_neg_sq_15_4_11`, `Complex.gaussHypergeometric_neg_sq_15_4_13`:
  DLMF 15.4.11 and 15.4.13.
* `Complex.mul_gaussHypergeometric_neg_sq_15_4_15`, `Complex.gaussHypergeometric_neg_sq_15_4_15`:
  DLMF 15.4.15.
* `Complex.gaussHypergeometric_sin_sq_15_4_12`, `Complex.gaussHypergeometric_sin_sq_15_4_14`:
  DLMF 15.4.12 and 15.4.14.
* `Complex.mul_gaussHypergeometric_sin_sq_15_4_16`, `Complex.gaussHypergeometric_sin_sq_15_4_16`,
  `Complex.sin_mul_gaussHypergeometric_one_half_one_half_three_halves_sin_sq`: DLMF 15.4.16 and
  its replacement at `a = 1/2`.
* `Complex.gaussHypergeometric_neg_tan_sq_15_4_8`: DLMF 15.4.8.
* `Complex.mul_gaussHypergeometric_neg_tan_sq_15_4_10`,
  `Complex.gaussHypergeometric_neg_tan_sq_15_4_10`,
  `Complex.tan_mul_gaussHypergeometric_one_half_one_three_halves_neg_tan_sq`: DLMF 15.4.10 and its
  replacement at `a = 1/2`.

## References

* NIST *Digital Library of Mathematical Functions*, 15.4.8 and 15.4.10–15.4.16,
  <https://dlmf.nist.gov/15.4>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.1,
  p. 64.
-/

public section

namespace Complex

open scoped Real

variable {z : ℂ}

/-! ### Argument `−z²` -/

private theorem sqrt_one_add_sq_add_mul_sub (z : ℂ) :
    (sqrt (1 + z ^ 2) + z) * (sqrt (1 + z ^ 2) - z) = 1 := by
  linear_combination sq_sqrt (1 + z ^ 2)

private theorem sqrt_one_add_sq_add_re_pos (hz : 1 + z ^ 2 ∈ slitPlane) :
    0 < (sqrt (1 + z ^ 2) + z).re := by
  rw [add_comm]
  exact add_sqrt_one_add_sq_re_pos hz

/-- `√(1 + z²) − z` and `√(1 + z²) + z` have inverse powers: they are inverse to each other and not
negative real, since their sum has nonnegative real part. -/
private theorem sqrt_one_add_sq_sub_cpow (z s : ℂ) :
    (sqrt (1 + z ^ 2) - z) ^ s = (sqrt (1 + z ^ 2) + z) ^ (-s) := by
  have hinv := inv_eq_of_mul_eq_one_right (sqrt_one_add_sq_add_mul_sub z)
  rw [← hinv, cpow_neg, inv_cpow _ _ fun h => ?_]
  have h1 := (arg_eq_pi_iff.1 h).1
  have h2 : (sqrt (1 + z ^ 2) - z).re < 0 := by
    rw [← hinv, inv_re]
    exact div_neg_of_neg_of_pos h1 (normSq_pos.2 (ne_of_apply_ne re h1.ne))
  have h3 := sqrt_re_nonneg (1 + z ^ 2)
  simp only [add_re, sub_re] at h1 h2
  linarith

private theorem one_sub_div_sqrt_sq_mem_slitPlane (hz : 1 + z ^ 2 ∈ slitPlane) :
    1 - (z / sqrt (1 + z ^ 2)) ^ 2 ∈ slitPlane := by
  have h : 1 - (z / sqrt (1 + z ^ 2)) ^ 2 = (1 + z ^ 2)⁻¹ := by
    have := slitPlane_ne_zero hz
    rw [div_pow, sq_sqrt]
    field_simp
    ring
  rwa [h, inv_mem_slitPlane_iff]

/-- `(1 + z/√(1 + z²))^s = (√(1 + z²) + z)^s / √(1 + z²)^s`. -/
private theorem one_add_div_sqrt_cpow (hz : 1 + z ^ 2 ∈ slitPlane) (s : ℂ) :
    (1 + z / sqrt (1 + z ^ 2)) ^ s = (sqrt (1 + z ^ 2) + z) ^ s / sqrt (1 + z ^ 2) ^ s := by
  have hS := (sqrt_re_pos_iff _).2 hz
  rw [← TauCeti.div_cpow_of_re_nonneg_of_re_pos (sqrt_one_add_sq_add_re_pos hz).le hS, add_div,
    div_self (ne_zero_of_re_pos hS)]

/-- `(1 − z/√(1 + z²))^s = (√(1 + z²) − z)^s / √(1 + z²)^s`. -/
private theorem one_sub_div_sqrt_cpow (hz : 1 + z ^ 2 ∈ slitPlane) (s : ℂ) :
    (1 - z / sqrt (1 + z ^ 2)) ^ s = (sqrt (1 + z ^ 2) - z) ^ s / sqrt (1 + z ^ 2) ^ s := by
  simpa [neg_div, ← sub_eq_add_neg] using one_add_div_sqrt_cpow (z := -z) (by simpa using hz) s

/-- Pfaff's transformation at the argument `−z²`. -/
private theorem gaussHypergeometric_neg_sq_pfaff (a b c : ℂ) (hz : 1 + z ^ 2 ∈ slitPlane) :
    gaussHypergeometric a b c (-z ^ 2) = sqrt (1 + z ^ 2) ^ (-(2 * a)) *
      gaussHypergeometric a (c - b) c ((z / sqrt (1 + z ^ 2)) ^ 2) := by
  have hS := (sqrt_re_pos_iff _).2 hz
  have harg : -z ^ 2 / (-z ^ 2 - 1) = (z / sqrt (1 + z ^ 2)) ^ 2 := by
    rw [div_pow, sq_sqrt, ← neg_add', neg_div_neg_eq, add_comm]
  have hpow : (1 + z ^ 2) ^ (-a) = sqrt (1 + z ^ 2) ^ (-(2 * a)) := by
    conv_lhs => rw [← sq_sqrt (1 + z ^ 2), sq, TauCeti.mul_cpow_of_re_pos hS hS]
    rw [← cpow_add _ _ (ne_zero_of_re_pos hS)]
    ring_nf
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_pfaff a b c
    (by rwa [sub_neg_eq_add]), harg, sub_neg_eq_add, hpow, gaussHypergeometric_def, mul_left_comm]

/-- **DLMF 15.4.11**: `F(−a, a; 1/2; −z²) = ((√(1 + z²) + z)^{2a} + (√(1 + z²) − z)^{2a})/2` for
`1 + z² ∈ slitPlane`. -/
theorem gaussHypergeometric_neg_sq_15_4_11 (a : ℂ) (hz : 1 + z ^ 2 ∈ slitPlane) :
    gaussHypergeometric (-a) a (1 / 2) (-z ^ 2) =
      ((sqrt (1 + z ^ 2) + z) ^ (2 * a) + (sqrt (1 + z ^ 2) - z) ^ (2 * a)) / 2 := by
  have hS : sqrt (1 + z ^ 2) ^ (-(2 * a)) ≠ 0 :=
    cpow_ne_zero_iff.2 (.inl (ne_zero_of_re_pos ((sqrt_re_pos_iff _).2 hz)))
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_comm, ← gaussHypergeometric_def,
    gaussHypergeometric_neg_sq_pfaff _ _ _ hz, sub_neg_eq_add,
    gaussHypergeometric_sq_15_4_7 a (one_sub_div_sqrt_sq_mem_slitPlane hz),
    one_add_div_sqrt_cpow hz, one_sub_div_sqrt_cpow hz, sqrt_one_add_sq_sub_cpow,
    sqrt_one_add_sq_sub_cpow, neg_neg]
  field_simp
  ring

/-- **DLMF 15.4.13**:
`F(a, 1 − a; 1/2; −z²) = ((√(1 + z²) + z)^{2a − 1} + (√(1 + z²) − z)^{2a − 1})/(2 √(1 + z²))` for
`1 + z² ∈ slitPlane`. -/
theorem gaussHypergeometric_neg_sq_15_4_13 (a : ℂ) (hz : 1 + z ^ 2 ∈ slitPlane) :
    gaussHypergeometric a (1 - a) (1 / 2) (-z ^ 2) =
      ((sqrt (1 + z ^ 2) + z) ^ (2 * a - 1) + (sqrt (1 + z ^ 2) - z) ^ (2 * a - 1)) /
        (2 * sqrt (1 + z ^ 2)) := by
  -- Euler's transformation takes this to 15.4.11 at `a - 1/2`
  have h := gaussHypergeometric_neg_sq_15_4_11 (a - 1 / 2) hz
  rw [show 2 * (a - 1 / 2) = 2 * a - 1 by ring] at h
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_euler, mul_left_comm,
    ← gaussHypergeometric_def, show 1 / 2 - a = -(a - 1 / 2) by ring,
    show 1 / 2 - (1 - a) = a - 1 / 2 by ring, h, sub_neg_eq_add,
    show -(a - 1 / 2) - (1 - a) = -2⁻¹ by ring, cpow_neg, ← sqrt]
  ring

/-- **DLMF 15.4.15**, multiplied out: `(2 − 4a) z F(a, 1 − a; 3/2; −z²)` is
`(√(1 + z²) + z)^{1 − 2a} − (√(1 + z²) − z)^{1 − 2a}` for `1 + z² ∈ slitPlane`. -/
theorem mul_gaussHypergeometric_neg_sq_15_4_15 (a : ℂ) (hz : 1 + z ^ 2 ∈ slitPlane) :
    (2 - 4 * a) * z * gaussHypergeometric a (1 - a) (3 / 2) (-z ^ 2) =
      (sqrt (1 + z ^ 2) + z) ^ (1 - 2 * a) - (sqrt (1 + z ^ 2) - z) ^ (1 - 2 * a) := by
  have hS := ne_zero_of_re_pos ((sqrt_re_pos_iff _).2 hz)
  have h := mul_gaussHypergeometric_sq_15_4_9 a (one_sub_div_sqrt_sq_mem_slitPlane hz)
  rw [one_add_div_sqrt_cpow hz, one_sub_div_sqrt_cpow hz, ← sub_div,
    eq_div_iff (cpow_ne_zero_iff.2 (.inl hS)), sub_eq_add_neg 1 (2 * a), cpow_add _ _ hS,
    cpow_one, ← sub_eq_add_neg] at h
  rw [← h, gaussHypergeometric_neg_sq_pfaff _ _ _ hz, show 3 / 2 - (1 - a) = 1 / 2 + a by ring]
  field_simp

/-- **DLMF 15.4.15**: `F(a, 1 − a; 3/2; −z²)` is
`((√(1 + z²) + z)^{1 − 2a} − (√(1 + z²) − z)^{1 − 2a})/((2 − 4a) z)` for `1 + z² ∈ slitPlane`,
`z ≠ 0` and `a ≠ 1/2`. -/
theorem gaussHypergeometric_neg_sq_15_4_15 {a : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) (hz₀ : z ≠ 0)
    (ha : a ≠ 1 / 2) :
    gaussHypergeometric a (1 - a) (3 / 2) (-z ^ 2) =
      ((sqrt (1 + z ^ 2) + z) ^ (1 - 2 * a) - (sqrt (1 + z ^ 2) - z) ^ (1 - 2 * a)) /
        ((2 - 4 * a) * z) := by
  have ha' : 2 - 4 * a ≠ 0 := fun h => ha (by linear_combination -h / 4)
  rw [eq_div_iff (mul_ne_zero ha' hz₀), mul_comm, mul_gaussHypergeometric_neg_sq_15_4_15 a hz]

/-! ### Argument `sin² z` -/

private theorem abs_re_lt_pi (hz : |z.re| < π / 2) : |z.re| < π :=
  hz.trans (half_lt_self Real.pi_pos)

/-- For `|Re z| < π`, `(cos z + i sin z)^s = e^{i s z}`. -/
private theorem cos_add_I_mul_sin_cpow (hz : |z.re| < π) (s : ℂ) :
    (cos z + I * sin z) ^ s = exp (s * z * I) := by
  have h := abs_lt.1 hz
  rw [mul_comm I, cos_add_sin_I, TauCeti.exp_cpow (by simpa using h.1) (by simpa using h.2.le),
    mul_assoc]

/-- For `|Re z| < π`, `(cos z − i sin z)^s = e^{−i s z}`. -/
private theorem cos_sub_I_mul_sin_cpow (hz : |z.re| < π) (s : ℂ) :
    (cos z - I * sin z) ^ s = exp (-(s * z) * I) := by
  simpa [← sub_eq_add_neg] using cos_add_I_mul_sin_cpow (z := -z) (by simpa using hz) s

private theorem one_add_I_mul_sin_sq (z : ℂ) : 1 + (I * sin z) ^ 2 = cos z ^ 2 := by
  linear_combination sin z ^ 2 * I_sq - sin_sq_add_cos_sq z

private theorem neg_I_mul_sin_sq (z : ℂ) : -(I * sin z) ^ 2 = sin z ^ 2 := by
  linear_combination -sin z ^ 2 * I_sq

/-- For `|Re z| < π/2`, the point `i sin z` lies in the domain `1 + w² ∈ slitPlane`. -/
private theorem one_add_I_mul_sin_sq_mem_slitPlane (hz : |z.re| < π / 2) :
    1 + (I * sin z) ^ 2 ∈ slitPlane := by
  rw [one_add_I_mul_sin_sq, sq]
  exact TauCeti.mul_mem_slitPlane_of_re_pos (cos_re_pos (abs_lt.1 hz)) (cos_re_pos (abs_lt.1 hz))

private theorem sqrt_one_add_I_mul_sin_sq (hz : |z.re| < π / 2) :
    sqrt (1 + (I * sin z) ^ 2) = cos z := by
  rw [one_add_I_mul_sin_sq, sqrt_sq_of_re_pos (cos_re_pos (abs_lt.1 hz))]

/-- **DLMF 15.4.12**: `F(−a, a; 1/2; sin² z) = cos (2 a z)` for `|Re z| < π/2`. -/
theorem gaussHypergeometric_sin_sq_15_4_12 (a : ℂ) (hz : |z.re| < π / 2) :
    gaussHypergeometric (-a) a (1 / 2) (sin z ^ 2) = cos (2 * a * z) := by
  have h := gaussHypergeometric_neg_sq_15_4_11 a (one_add_I_mul_sin_sq_mem_slitPlane hz)
  rwa [neg_I_mul_sin_sq, sqrt_one_add_I_mul_sin_sq hz,
    cos_add_I_mul_sin_cpow (abs_re_lt_pi hz),
    cos_sub_I_mul_sin_cpow (abs_re_lt_pi hz), ← cos] at h

/-- **DLMF 15.4.14**: `F(a, 1 − a; 1/2; sin² z) = cos ((2 a − 1) z) / cos z` for `|Re z| < π/2`. -/
theorem gaussHypergeometric_sin_sq_15_4_14 (a : ℂ) (hz : |z.re| < π / 2) :
    gaussHypergeometric a (1 - a) (1 / 2) (sin z ^ 2) = cos ((2 * a - 1) * z) / cos z := by
  have h := gaussHypergeometric_neg_sq_15_4_13 a (one_add_I_mul_sin_sq_mem_slitPlane hz)
  rwa [neg_I_mul_sin_sq, sqrt_one_add_I_mul_sin_sq hz,
    cos_add_I_mul_sin_cpow (abs_re_lt_pi hz),
    cos_sub_I_mul_sin_cpow (abs_re_lt_pi hz), ← div_div, ← cos] at h

/-- The case `a = 1/2` of DLMF 15.4.16, multiplied out: `sin z F(1/2, 1/2; 3/2; sin² z) = z` for
`|Re z| < π/2`. -/
theorem sin_mul_gaussHypergeometric_one_half_one_half_three_halves_sin_sq (hz : |z.re| < π / 2) :
    sin z * gaussHypergeometric (1 / 2) (1 / 2) (3 / 2) (sin z ^ 2) = z := by
  have h := mul_gaussHypergeometric_one_half_one_half_three_halves_neg_sq
    (one_add_I_mul_sin_sq_mem_slitPlane hz)
  have hb := abs_lt.1 hz
  rw [neg_I_mul_sin_sq, sqrt_one_add_I_mul_sin_sq hz, add_comm, mul_comm I (sin z), cos_add_sin_I,
    log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])] at h
  exact mul_right_cancel₀ I_ne_zero (by linear_combination h)

private theorem sin_ne_zero_of_abs_re_lt (hz : |z.re| < π / 2) (hz₀ : z ≠ 0) : sin z ≠ 0 :=
  left_ne_zero_of_mul
    ((sin_mul_gaussHypergeometric_one_half_one_half_three_halves_sin_sq hz).symm ▸ hz₀)

/-- **DLMF 15.4.16**, multiplied out:
`(2 a − 1) sin z F(a, 1 − a; 3/2; sin² z) = sin ((2 a − 1) z)` for `|Re z| < π/2`. -/
theorem mul_gaussHypergeometric_sin_sq_15_4_16 (a : ℂ) (hz : |z.re| < π / 2) :
    (2 * a - 1) * sin z * gaussHypergeometric a (1 - a) (3 / 2) (sin z ^ 2) =
      sin ((2 * a - 1) * z) := by
  have h := mul_gaussHypergeometric_neg_sq_15_4_15 a (one_add_I_mul_sin_sq_mem_slitPlane hz)
  rw [neg_I_mul_sin_sq, sqrt_one_add_I_mul_sin_sq hz,
    cos_add_I_mul_sin_cpow (abs_re_lt_pi hz),
    cos_sub_I_mul_sin_cpow (abs_re_lt_pi hz),
    show (1 - 2 * a) * z = -((2 * a - 1) * z) by ring, neg_neg] at h
  rw [sin.eq_1 ((2 * a - 1) * z)]
  linear_combination (I / 2) * h + (2 * a - 1) * sin z *
    gaussHypergeometric a (1 - a) (3 / 2) (sin z ^ 2) * I_sq

/-- **DLMF 15.4.16**: `F(a, 1 − a; 3/2; sin² z) = sin ((2 a − 1) z) / ((2 a − 1) sin z)` for
`|Re z| < π/2`, `z ≠ 0` and `a ≠ 1/2`. -/
theorem gaussHypergeometric_sin_sq_15_4_16 {a : ℂ} (hz : |z.re| < π / 2) (hz₀ : z ≠ 0)
    (ha : a ≠ 1 / 2) :
    gaussHypergeometric a (1 - a) (3 / 2) (sin z ^ 2) =
      sin ((2 * a - 1) * z) / ((2 * a - 1) * sin z) := by
  have ha' : 2 * a - 1 ≠ 0 := fun h => ha (by linear_combination h / 2)
  rw [eq_div_iff (mul_ne_zero ha' (sin_ne_zero_of_abs_re_lt hz hz₀)), mul_comm,
    mul_gaussHypergeometric_sin_sq_15_4_16 a hz]

/-! ### Argument `−tan² z` -/

private theorem I_mul_tan_sq (z : ℂ) : (I * tan z) ^ 2 = -tan z ^ 2 := by
  linear_combination tan z ^ 2 * I_sq

/-- For `|Re z| < π/2`, `1 + tan² z = cos⁻² z` lies in the slit plane. -/
private theorem one_sub_I_mul_tan_sq_mem_slitPlane (hz : |z.re| < π / 2) :
    1 - (I * tan z) ^ 2 ∈ slitPlane := by
  have hc := cos_re_pos (abs_lt.1 hz)
  rw [I_mul_tan_sq, sub_neg_eq_add, ← inv_mem_slitPlane_iff,
    inv_one_add_tan_sq (ne_zero_of_re_pos hc), sq]
  exact TauCeti.mul_mem_slitPlane_of_re_pos hc hc

/-- For `|Re z| < π/2`, `(1 + i tan z)^s = e^{i s z} / cos^s z`. -/
private theorem one_add_I_mul_tan_cpow (hz : |z.re| < π / 2) (s : ℂ) :
    (1 + I * tan z) ^ s = exp (s * z * I) / cos z ^ s := by
  have hc := cos_re_pos (abs_lt.1 hz)
  have hre : 0 ≤ (cos z + I * sin z).re := by
    rw [mul_comm I, cos_add_sin_I, exp_re]
    exact mul_nonneg (Real.exp_pos _).le (by
      simpa using (Real.cos_pos_of_mem_Ioo (abs_lt.1 hz)).le)
  rw [← cos_add_I_mul_sin_cpow (abs_re_lt_pi hz),
    ← TauCeti.div_cpow_of_re_nonneg_of_re_pos hre hc, add_div,
    div_self (ne_zero_of_re_pos hc), mul_div_assoc, ← tan_eq_sin_div_cos]

/-- For `|Re z| < π/2`, `(1 − i tan z)^s = e^{−i s z} / cos^s z`. -/
private theorem one_sub_I_mul_tan_cpow (hz : |z.re| < π / 2) (s : ℂ) :
    (1 - I * tan z) ^ s = exp (-(s * z) * I) / cos z ^ s := by
  simpa [← sub_eq_add_neg] using one_add_I_mul_tan_cpow (z := -z) (by simpa using hz) s

/-- **DLMF 15.4.8**: `F(a, 1/2 + a; 1/2; −tan² z) = cos^{2a} z cos (2 a z)` for
`|Re z| < π/2`. -/
theorem gaussHypergeometric_neg_tan_sq_15_4_8 (a : ℂ) (hz : |z.re| < π / 2) :
    gaussHypergeometric a (1 / 2 + a) (1 / 2) (-tan z ^ 2) =
      cos z ^ (2 * a) * cos (2 * a * z) := by
  have h := gaussHypergeometric_sq_15_4_7 a (one_sub_I_mul_tan_sq_mem_slitPlane hz)
  rw [I_mul_tan_sq, one_add_I_mul_tan_cpow hz, one_sub_I_mul_tan_cpow hz, cpow_neg, div_inv_eq_mul,
    div_inv_eq_mul, neg_mul (2 * a), neg_neg] at h
  rw [h, cos.eq_1 (2 * a * z)]
  ring

/-- **DLMF 15.4.10**, multiplied out:
`(1 − 2 a) sin z F(a, 1/2 + a; 3/2; −tan² z) = cos^{2a} z sin ((1 − 2 a) z)` for
`|Re z| < π/2`. -/
theorem mul_gaussHypergeometric_neg_tan_sq_15_4_10 (a : ℂ) (hz : |z.re| < π / 2) :
    (1 - 2 * a) * sin z * gaussHypergeometric a (1 / 2 + a) (3 / 2) (-tan z ^ 2) =
      cos z ^ (2 * a) * sin ((1 - 2 * a) * z) := by
  have hc := ne_zero_of_re_pos (cos_re_pos (abs_lt.1 hz))
  have h := mul_gaussHypergeometric_sq_15_4_9 a (one_sub_I_mul_tan_sq_mem_slitPlane hz)
  rw [I_mul_tan_sq, one_add_I_mul_tan_cpow hz, one_sub_I_mul_tan_cpow hz, ← sub_div,
    cpow_sub _ _ hc, cpow_one, div_div_eq_mul_div, eq_div_iff hc] at h
  rw [sin.eq_1 ((1 - 2 * a) * z), ← tan_mul_cos hc]
  linear_combination (-I / 2) * h + (1 - 2 * a) * tan z * cos z *
    gaussHypergeometric a (1 / 2 + a) (3 / 2) (-tan z ^ 2) * I_sq

/-- **DLMF 15.4.10**:
`F(a, 1/2 + a; 3/2; −tan² z) = cos^{2a} z sin ((1 − 2 a) z) / ((1 − 2 a) sin z)` for
`|Re z| < π/2`, `z ≠ 0` and `a ≠ 1/2`. -/
theorem gaussHypergeometric_neg_tan_sq_15_4_10 {a : ℂ} (hz : |z.re| < π / 2) (hz₀ : z ≠ 0)
    (ha : a ≠ 1 / 2) :
    gaussHypergeometric a (1 / 2 + a) (3 / 2) (-tan z ^ 2) =
      cos z ^ (2 * a) * sin ((1 - 2 * a) * z) / ((1 - 2 * a) * sin z) := by
  have ha' : 1 - 2 * a ≠ 0 := fun h => ha (by linear_combination -h / 2)
  rw [eq_div_iff (mul_ne_zero ha' (sin_ne_zero_of_abs_re_lt hz hz₀)), mul_comm,
    mul_gaussHypergeometric_neg_tan_sq_15_4_10 a hz]

/-- The case `a = 1/2` of DLMF 15.4.10, multiplied out: `tan z F(1/2, 1; 3/2; −tan² z) = z` for
`|Re z| < π/2`. -/
theorem tan_mul_gaussHypergeometric_one_half_one_three_halves_neg_tan_sq (hz : |z.re| < π / 2) :
    tan z * gaussHypergeometric (1 / 2) 1 (3 / 2) (-tan z ^ 2) = z := by
  have hb := abs_lt.1 hz
  rw [mul_gaussHypergeometric_one_half_one_three_halves_neg_sq (by
    simpa [I_mul_tan_sq] using one_sub_I_mul_tan_sq_mem_slitPlane hz),
    arctan_tan (fun h => ?_) hb.1 hb.2.le]
  simp [h] at hb

end Complex
