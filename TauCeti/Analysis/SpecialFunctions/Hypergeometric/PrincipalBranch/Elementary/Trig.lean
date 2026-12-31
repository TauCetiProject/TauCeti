/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Complex.IPow
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Elementary.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.AddSqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Pow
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

/-- Pfaff's transformation at the argument `−z²`. -/
private theorem gaussHypergeometric_neg_sq_pfaff (a b c : ℂ) (hz : 1 + z ^ 2 ∈ slitPlane) :
    gaussHypergeometric a b c (-z ^ 2) = sqrt (1 + z ^ 2) ^ (-(2 * a)) *
      gaussHypergeometric a (c - b) c ((z / sqrt (1 + z ^ 2)) ^ 2) := by
  have hS := (sqrt_re_pos_iff _).2 hz
  have hpow : (1 + z ^ 2) ^ (-a) = sqrt (1 + z ^ 2) ^ (-(2 * a)) := by
    conv_lhs => rw [← sq_sqrt (1 + z ^ 2), sq, TauCeti.mul_cpow_of_re_pos hS hS]
    rw [← cpow_add _ _ (ne_zero_of_re_pos hS)]
    ring_nf
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_pfaff a b c
    (by rwa [sub_neg_eq_add]), neg_sq_div_neg_sq_sub_one, sub_neg_eq_add, hpow,
    gaussHypergeometric_def, mul_left_comm]

/-- **DLMF 15.4.11**: `F(−a, a; 1/2; −z²) = ((√(1 + z²) + z)^{2a} + (√(1 + z²) − z)^{2a})/2` for
`1 + z² ∈ slitPlane`. -/
theorem gaussHypergeometric_neg_sq_15_4_11 (a : ℂ) (hz : 1 + z ^ 2 ∈ slitPlane) :
    gaussHypergeometric (-a) a (1 / 2) (-z ^ 2) =
      ((sqrt (1 + z ^ 2) + z) ^ (2 * a) + (sqrt (1 + z ^ 2) - z) ^ (2 * a)) / 2 := by
  have hS : sqrt (1 + z ^ 2) ^ (2 * a) ≠ 0 :=
    cpow_ne_zero_iff.2 (.inl (ne_zero_of_re_pos ((sqrt_re_pos_iff _).2 hz)))
  rw [gaussHypergeometric_neg_sq_pfaff (-a) a _ hz, sub_eq_add_neg (1 / 2 : ℂ) a]
  rw [gaussHypergeometric_sq_15_4_7 (-a) (one_sub_div_sqrt_sq_mem_slitPlane hz)]
  simp only [mul_neg, neg_neg, one_add_div_sqrt_cpow hz, one_sub_div_sqrt_cpow hz]
  field_simp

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
  have he : (1 / 2 : ℂ) - a - (1 - a) = -2⁻¹ := by ring
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_euler, he]
  rw [mul_left_comm, ← gaussHypergeometric_def, ← neg_sub a (1 / 2),
    show 1 / 2 - (1 - a) = a - 1 / 2 by ring, h]
  rw [sub_neg_eq_add, cpow_neg, ← sqrt]
  ring

/-- **DLMF 15.4.15**, multiplied out: `(2 − 4a) z F(a, 1 − a; 3/2; −z²)` is
`(√(1 + z²) + z)^{1 − 2a} − (√(1 + z²) − z)^{1 − 2a}` for `1 + z² ∈ slitPlane`. -/
theorem mul_gaussHypergeometric_neg_sq_15_4_15 (a : ℂ) (hz : 1 + z ^ 2 ∈ slitPlane) :
    (2 - 4 * a) * z * gaussHypergeometric a (1 - a) (3 / 2) (-z ^ 2) =
      (sqrt (1 + z ^ 2) + z) ^ (1 - 2 * a) - (sqrt (1 + z ^ 2) - z) ^ (1 - 2 * a) := by
  have hS := ne_zero_of_re_pos ((sqrt_re_pos_iff _).2 hz)
  have h := mul_gaussHypergeometric_sq_15_4_9 a (one_sub_div_sqrt_sq_mem_slitPlane hz)
  simp only [one_add_div_sqrt_cpow hz, one_sub_div_sqrt_cpow hz, ← sub_div] at h
  have he : sqrt (1 + z ^ 2) ^ (1 - 2 * a) =
      sqrt (1 + z ^ 2) * sqrt (1 + z ^ 2) ^ (-(2 * a)) := by
    rw [sub_eq_add_neg, cpow_add _ _ hS, cpow_one]
  rw [eq_div_iff (cpow_ne_zero_iff.2 (.inl hS)), he] at h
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

private theorem neg_I_mul_sin_sq (z : ℂ) : -(I * sin z) ^ 2 = sin z ^ 2 := by
  rw [I_mul_sq, neg_neg]

/-- **DLMF 15.4.12**: `F(−a, a; 1/2; sin² z) = cos (2 a z)` for `|Re z| < π/2`. -/
theorem gaussHypergeometric_sin_sq_15_4_12 (a : ℂ) (hz : |z.re| < π / 2) :
    gaussHypergeometric (-a) a (1 / 2) (sin z ^ 2) = cos (2 * a * z) := by
  have h := gaussHypergeometric_neg_sq_15_4_11 a (one_add_I_mul_sin_sq_mem_slitPlane hz)
  rwa [neg_I_mul_sin_sq, sqrt_one_add_I_mul_sin_sq hz,
    cos_add_I_mul_sin_cpow (Set.mem_Ioc_of_Ioo (abs_lt.mp (abs_re_lt_pi hz))),
    cos_sub_I_mul_sin_cpow (Set.mem_Ico_of_Ioo (abs_lt.mp (abs_re_lt_pi hz))), ← cos] at h

/-- **DLMF 15.4.14**: `F(a, 1 − a; 1/2; sin² z) = cos ((2 a − 1) z) / cos z` for `|Re z| < π/2`. -/
theorem gaussHypergeometric_sin_sq_15_4_14 (a : ℂ) (hz : |z.re| < π / 2) :
    gaussHypergeometric a (1 - a) (1 / 2) (sin z ^ 2) = cos ((2 * a - 1) * z) / cos z := by
  have h := gaussHypergeometric_neg_sq_15_4_13 a (one_add_I_mul_sin_sq_mem_slitPlane hz)
  rwa [neg_I_mul_sin_sq, sqrt_one_add_I_mul_sin_sq hz,
    cos_add_I_mul_sin_cpow (Set.mem_Ioc_of_Ioo (abs_lt.mp (abs_re_lt_pi hz))),
    cos_sub_I_mul_sin_cpow (Set.mem_Ico_of_Ioo (abs_lt.mp (abs_re_lt_pi hz))),
    ← div_div, ← cos] at h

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

/-- **DLMF 15.4.16**, multiplied out:
`(2 a − 1) sin z F(a, 1 − a; 3/2; sin² z) = sin ((2 a − 1) z)` for `|Re z| < π/2`. -/
theorem mul_gaussHypergeometric_sin_sq_15_4_16 (a : ℂ) (hz : |z.re| < π / 2) :
    (2 * a - 1) * sin z * gaussHypergeometric a (1 - a) (3 / 2) (sin z ^ 2) =
      sin ((2 * a - 1) * z) := by
  have h := mul_gaussHypergeometric_neg_sq_15_4_15 a (one_add_I_mul_sin_sq_mem_slitPlane hz)
  rw [neg_I_mul_sin_sq, sqrt_one_add_I_mul_sin_sq hz,
    cos_add_I_mul_sin_cpow (Set.mem_Ioc_of_Ioo (abs_lt.mp (abs_re_lt_pi hz))),
    cos_sub_I_mul_sin_cpow (Set.mem_Ico_of_Ioo (abs_lt.mp (abs_re_lt_pi hz))),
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
  rw [eq_div_iff (mul_ne_zero ha' (sin_ne_zero_of_abs_re_lt (abs_re_lt_pi hz) hz₀)), mul_comm,
    mul_gaussHypergeometric_sin_sq_15_4_16 a hz]

/-! ### Argument `−tan² z` -/

/-- **DLMF 15.4.8**: `F(a, 1/2 + a; 1/2; −tan² z) = cos^{2a} z cos (2 a z)` for
`|Re z| < π/2`. -/
theorem gaussHypergeometric_neg_tan_sq_15_4_8 (a : ℂ) (hz : |z.re| < π / 2) :
    gaussHypergeometric a (1 / 2 + a) (1 / 2) (-tan z ^ 2) =
      cos z ^ (2 * a) * cos (2 * a * z) := by
  have h := gaussHypergeometric_sq_15_4_7 a (one_sub_I_mul_tan_sq_mem_slitPlane hz)
  simp only [I_mul_sq, one_add_I_mul_tan_cpow hz, one_sub_I_mul_tan_cpow hz] at h
  simp only [cpow_neg, div_inv_eq_mul, neg_mul (2 * a), neg_neg] at h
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
  rw [I_mul_sq, one_add_I_mul_tan_cpow hz, one_sub_I_mul_tan_cpow hz, ← sub_div,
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
  rw [eq_div_iff (mul_ne_zero ha' (sin_ne_zero_of_abs_re_lt (abs_re_lt_pi hz) hz₀)), mul_comm,
    mul_gaussHypergeometric_neg_tan_sq_15_4_10 a hz]

/-- The case `a = 1/2` of DLMF 15.4.10, multiplied out: `tan z F(1/2, 1; 3/2; −tan² z) = z` for
`|Re z| < π/2`. -/
theorem tan_mul_gaussHypergeometric_one_half_one_three_halves_neg_tan_sq (hz : |z.re| < π / 2) :
    tan z * gaussHypergeometric (1 / 2) 1 (3 / 2) (-tan z ^ 2) = z := by
  have hb := abs_lt.1 hz
  rw [mul_gaussHypergeometric_one_half_one_three_halves_neg_sq (by
    simpa [I_mul_sq] using one_sub_I_mul_tan_sq_mem_slitPlane hz),
    arctan_tan (fun h => ?_) hb.1 hb.2.le]
  simp [h] at hb

end Complex
