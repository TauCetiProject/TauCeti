/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Pow.Inversion
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# Connection formulas between Kummer's solutions

Kummer's six solutions of the hypergeometric equation, two at each of the singular points `0`, `1`
and `∞`, are, with principal powers and with `F = Complex.gaussHypergeometric` the principal branch
of the Gauss function on the cut plane `1 - z ∈ slitPlane`,

* `w₁ = F(a, b; c; z)` and `w₂ = z^{1-c} F(a - c + 1, b - c + 1; 2 - c; z)`;
* `w₃ = F(a, b; a + b - c + 1; 1 - z)` and
  `w₄ = (1 - z)^{c-a-b} F(c - a, c - b; c - a - b + 1; 1 - z)`;
* `w₅ = e^{aπi} z^{-a} F(a, a - c + 1; a - b + 1; 1/z)` and
  `w₆ = e^{bπi} z^{-b} F(b, b - c + 1; b - a + 1; 1/z)` on the upper half-plane.

Any three of them are linearly related. This file proves the relations DLMF 15.10.17–15.10.36, whose
coefficients are quotients of Gamma functions. Interchanging `a` and `b` fixes `w₁, …, w₄` and
interchanges `w₅` and `w₆`; this carries each relation with `w₅` alone into one with `w₆`.

The relations between `w₁, …, w₄` hold where `z` and `1 - z` lie in the slit plane. Those with `w₅`
or `w₆` are stated for `z` off the real axis, except 15.10.27, where the phase factors cancel and
which holds for `z - 1` in the slit plane. DLMF prints these for the upper half-plane; on the lower
half-plane they hold with `i` replaced by `-i` throughout, also in `w₅` and `w₆`. Both cases
are covered by one statement, in which a printed phase factor `e^{sπi}` is
`exp (Real.sign z.im * (s * π * I))`.

Each relation is first proved for Olver's function
`𝐅 = Complex.regularizedGaussHypergeometric` in place of `F`. In that form it has reciprocal Gamma
functions and at most one factor `sin (π s) / π` as coefficients, and it holds for all complex
`a`, `b`, `c`; of two relations that differ by the interchange of `a` and `b` only the one with `w₅`
is stated for `𝐅`.

The relations for `F` have conditions on the parameters:

* 15.10.17–15.10.20 need `c ∉ ℤ`, 15.10.21–15.10.24 need `c - a - b ∉ ℤ`, and 15.10.25–15.10.28 need
  `a - b ∉ ℤ`;
* 15.10.29–15.10.36 need that the third parameters of the two functions on the right, and the
  argument of the second Gamma function in the numerators (for instance `a - c + 1` in 15.10.29),
  are not `0, -1, -2, …`.

In every relation the Gamma function of the third parameter of the function on the left is a factor
of both numerators. It may have a pole: with Lean's value `Γ(-k) = 0` both sides are then `0`.

## Main results

The name of a relation gives the solution on the left and the two solutions on the right; for `w₁`
on the left nothing is written.

* `Complex.regularizedGaussHypergeometric_w3_eq_w1_w2` and the theorems following it: the relations
  for `𝐅`. Those between `w₁`, `w₃`, `w₄` and between `w₁`, `w₅`, `w₆` on the cut plane of `-z` are
  `Complex.regularizedGaussHypergeometric_connection_one` and
  `Complex.regularizedGaussHypergeometric_connection_infty`.
* `Complex.gaussHypergeometric_w3_eq_w1_w2`, `..._w4_eq_w1_w2`, `..._w5_eq_w1_w2`:
  DLMF 15.10.17–15.10.19, and `Complex.gaussHypergeometric_w6_eq_w1_w2`: DLMF 15.10.20.
* `Complex.gaussHypergeometric_eq_w3_w4`, `..._w2_eq_w3_w4`, `..._w5_eq_w3_w4`:
  DLMF 15.10.21–15.10.23, and `Complex.gaussHypergeometric_w6_eq_w3_w4`: DLMF 15.10.24.
* `Complex.gaussHypergeometric_eq_w5_w6`, `..._w2_eq_w5_w6`, `..._w3_eq_w5_w6`, `..._w4_eq_w5_w6`:
  DLMF 15.10.25–15.10.28. The first is also stated separately for the two half-planes, as
  `Complex.gaussHypergeometric_eq_w5_w6_of_im_pos` and
  `Complex.gaussHypergeometric_eq_w5_w6_of_im_neg`.
* `Complex.gaussHypergeometric_eq_w3_w5`, `..._eq_w3_w6`, `..._eq_w4_w5`, `..._eq_w4_w6`:
  DLMF 15.10.29–15.10.32.
* `Complex.gaussHypergeometric_w2_eq_w3_w5`, `..._w2_eq_w3_w6`, `..._w2_eq_w4_w5`,
  `..._w2_eq_w4_w6`: DLMF 15.10.33–15.10.36.

## References

* NIST *Digital Library of Mathematical Functions*, 15.10.17–15.10.36,
  <https://dlmf.nist.gov/15.10.ii>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §14.4, pp. 285–286.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.3.2 and Corollary 2.3.3,
  pp. 78–79.

The relations 15.10.17–15.10.28 are proved for Mathlib's series, on overlaps of its disks of
convergence, in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/Solutions/Connections.lean` and `DLMF/Hypergeometric/Kummer.lean`. The
reduction of these relations to one another by changes of the parameters follows that source.
-/

public section

open scoped Real

namespace Complex

variable {a b c z : ℂ}

/-! ### The regularized connection formulas -/

/-- The regularized form of **DLMF 15.10.17**, `w₃` in terms of `w₁` and `w₂`. -/
theorem regularizedGaussHypergeometric_w3_eq_w1_w2 (a b c : ℂ) (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    sin (π * c) / π * regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) =
      (Gamma (a - c + 1) * Gamma (b - c + 1))⁻¹ * regularizedGaussHypergeometric a b c z -
        (Gamma a * Gamma b)⁻¹ *
          (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  have h := regularizedGaussHypergeometric_connection_one a b (a + b - c + 1) hz₁
    (by rwa [sub_sub_cancel])
  simp only [sub_sub_cancel, show a + b - c + 1 - a = b - c + 1 by ring,
    show a + b - c + 1 - b = a - c + 1 by ring, show b - c + 1 - b = 1 - c by ring,
    show a + b - (a + b - c + 1) + 1 = c by ring, show 1 - c + 1 = 2 - c by ring, mul_one_sub,
    sin_pi_sub, regularizedGaussHypergeometric_comm (b - c + 1)] at h
  linear_combination h

/-- Euler's transformation of the function in `w₂`. -/
private theorem euler_w2 (a b c z : ℂ) :
    regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
      (1 - z) ^ (c - a - b) * regularizedGaussHypergeometric (1 - a) (1 - b) (2 - c) z := by
  rw [regularizedGaussHypergeometric_euler, show 2 - c - (a - c + 1) = 1 - a by ring,
    show 2 - c - (b - c + 1) = 1 - b by ring, show 1 - a - (b - c + 1) = c - a - b by ring]

/-- The regularized form of **DLMF 15.10.18**, `w₄` in terms of `w₁` and `w₂`. -/
theorem regularizedGaussHypergeometric_w4_eq_w1_w2 (a b c : ℂ) (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    sin (π * c) / π * ((1 - z) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) =
      (Gamma (1 - a) * Gamma (1 - b))⁻¹ * regularizedGaussHypergeometric a b c z -
        (Gamma (c - a) * Gamma (c - b))⁻¹ *
          (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  have h := regularizedGaussHypergeometric_w3_eq_w1_w2 (c - a) (c - b) c hz₀ hz₁
  simp only [show c - a + (c - b) - c + 1 = c - a - b + 1 by ring,
    show c - a - c + 1 = 1 - a by ring, show c - b - c + 1 = 1 - b by ring] at h
  rw [regularizedGaussHypergeometric_euler a b c z, euler_w2]
  linear_combination (1 - z) ^ (c - a - b) * h

/-- Euler's transformation of `w₃`. -/
private theorem euler_w3 (a b c z : ℂ) :
    regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) =
      z ^ (1 - c) *
        regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (a + b - c + 1) (1 - z) := by
  rw [regularizedGaussHypergeometric_euler, sub_sub_cancel,
    show a + b - c + 1 - a = b - c + 1 by ring, show a + b - c + 1 - b = a - c + 1 by ring,
    show b - c + 1 - b = 1 - c by ring, regularizedGaussHypergeometric_comm]

/-- Euler's transformation of the function in `w₄`. -/
private theorem euler_w4 (a b c z : ℂ) :
    regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
      z ^ (1 - c) * regularizedGaussHypergeometric (1 - a) (1 - b) (c - a - b + 1) (1 - z) := by
  rw [regularizedGaussHypergeometric_euler, sub_sub_cancel,
    show c - a - b + 1 - (c - a) = 1 - b by ring, show c - a - b + 1 - (c - b) = 1 - a by ring,
    show 1 - b - (c - b) = 1 - c by ring, regularizedGaussHypergeometric_comm]

/-- The regularized form of **DLMF 15.10.22**, `w₂` in terms of `w₃` and `w₄`. -/
theorem regularizedGaussHypergeometric_w2_eq_w3_w4 (a b c : ℂ) (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    sin (π * (c - a - b)) / π *
        (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) =
      (Gamma (1 - a) * Gamma (1 - b))⁻¹ *
          regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) -
        (Gamma (a - c + 1) * Gamma (b - c + 1))⁻¹ * ((1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  have h := regularizedGaussHypergeometric_connection_one (a - c + 1) (b - c + 1) (2 - c) hz₀ hz₁
  simp only [show 2 - c - (a - c + 1) = 1 - a by ring, show 2 - c - (b - c + 1) = 1 - b by ring,
    show 1 - a - (b - c + 1) = c - a - b by ring,
    show a - c + 1 + (b - c + 1) - (2 - c) + 1 = a + b - c + 1 by ring] at h
  rw [euler_w3, euler_w4]
  linear_combination z ^ (1 - c) * h

/-- The phase factors are additive in the exponent. -/
private theorem phase_add (s x y : ℂ) :
    exp (s * ((x + y) * π * I)) = exp (s * (x * π * I)) * exp (s * (y * π * I)) := by
  rw [← exp_add]
  ring_nf

/-- The regularized form of **DLMF 15.10.25** off the real axis, `w₁` in terms of `w₅` and `w₆`. -/
theorem regularizedGaussHypergeometric_eq_w5_w6 (a b c : ℂ) (hz : z.im ≠ 0) :
    sin (π * (b - a)) / π * regularizedGaussHypergeometric a b c z =
      (Gamma b * Gamma (c - a))⁻¹ * (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
          regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) -
        (Gamma a * Gamma (c - b))⁻¹ * (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
          regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  rw [exp_sign_im_mul_cpow_neg hz, exp_sign_im_mul_cpow_neg hz,
    regularizedGaussHypergeometric_connection_infty a b c
      (mem_slitPlane_iff.mpr (.inr (by simpa using hz)))]
  ring

/-- The product of `z ^ (1 - c)` with the expression of `w₅` for the parameters of `w₂`. -/
private theorem cpow_mul_phase (hz₀ : z ≠ 0) (a c : ℂ) :
    z ^ (1 - c) * (exp (Real.sign z.im * ((a - c + 1) * π * I)) * z ^ (-(a - c + 1))) =
      exp (Real.sign z.im * ((1 - c) * π * I)) *
        (exp (Real.sign z.im * (a * π * I)) * z ^ (-a)) := by
  rw [show a - c + 1 = 1 - c + a by ring, phase_add, show -a = 1 - c + -(1 - c + a) by ring,
    cpow_add _ _ hz₀]
  ring

/-- The regularized form of **DLMF 15.10.26** off the real axis, `w₂` in terms of `w₅` and `w₆`. -/
theorem regularizedGaussHypergeometric_w2_eq_w5_w6 (a b c : ℂ) (hz : z.im ≠ 0) :
    sin (π * (b - a)) / π *
        (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) =
      exp (Real.sign z.im * ((1 - c) * π * I)) * (Gamma (1 - a) * Gamma (b - c + 1))⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) -
        exp (Real.sign z.im * ((1 - c) * π * I)) * (Gamma (1 - b) * Gamma (a - c + 1))⁻¹ *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  have hz₀ : z ≠ 0 := fun h => hz (by rw [h, zero_im])
  have h := regularizedGaussHypergeometric_eq_w5_w6 (a - c + 1) (b - c + 1) (2 - c) hz
  simp only [show b - c + 1 - (a - c + 1) = b - a by ring,
    show a - c + 1 - (b - c + 1) = a - b by ring,
    show 2 - c - (a - c + 1) = 1 - a by ring, show 2 - c - (b - c + 1) = 1 - b by ring,
    show a - c + 1 - (2 - c) + 1 = a by ring, show b - c + 1 - (2 - c) + 1 = b by ring,
    regularizedGaussHypergeometric_comm (a - c + 1) a,
    regularizedGaussHypergeometric_comm (b - c + 1) b] at h
  linear_combination z ^ (1 - c) * h +
    (Gamma (1 - a) * Gamma (b - c + 1))⁻¹ *
      regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ * cpow_mul_phase hz₀ a c -
    (Gamma (1 - b) * Gamma (a - c + 1))⁻¹ *
      regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹ * cpow_mul_phase hz₀ b c

/-- The regularized form of **DLMF 15.10.27** off the half-line `(-∞, 1]`, `w₃` in terms of `w₅` and
`w₆`. The phase factors cancel, and for real `z > 1` they are `1`. -/
theorem regularizedGaussHypergeometric_w3_eq_w5_w6 (a b c : ℂ) (hz : z - 1 ∈ slitPlane) :
    sin (π * (b - a)) / π * regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) =
      exp (Real.sign z.im * (-a * π * I)) * (Gamma b * Gamma (b - c + 1))⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) -
        exp (Real.sign z.im * (-b * π * I)) * (Gamma a * Gamma (a - c + 1))⁻¹ *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  have h := regularizedGaussHypergeometric_connection_inv_one_sub a b (a + b - c + 1) (z := 1 - z)
    (by rwa [neg_sub])
  have hE (x : ℂ) : exp (Real.sign z.im * (-x * π * I)) * exp (Real.sign z.im * (x * π * I)) =
      1 := by
    rw [← phase_add, neg_add_cancel, zero_mul, zero_mul, mul_zero, exp_zero]
  simp only [sub_sub_cancel, show a + b - c + 1 - a = b - c + 1 by ring,
    show a + b - c + 1 - b = a - c + 1 by ring] at h
  linear_combination h - z ^ (-a) * (Gamma b * Gamma (b - c + 1))⁻¹ *
      regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ * hE a +
    z ^ (-b) * (Gamma a * Gamma (a - c + 1))⁻¹ *
      regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹ * hE b

/-- The powers in the two expressions of `w₅` that differ by Euler's transformation. -/
private theorem phase_mul_cpow_mul_one_sub_inv_cpow (hz : z.im ≠ 0) (a b c : ℂ) :
    exp (Real.sign z.im * (a * π * I)) * z ^ (-a) * (1 - z⁻¹) ^ (c - a - b) =
      (1 - z) ^ (c - a - b) * (exp (Real.sign z.im * ((c - b) * π * I)) * z ^ (-(c - b))) := by
  have hz' : -z ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hz))
  rw [exp_sign_im_mul_cpow_neg hz, exp_sign_im_mul_cpow_neg hz, ← neg_cpow_mul_one_sub_inv_cpow hz',
    mul_right_comm, ← cpow_add _ _ (slitPlane_ne_zero hz')]
  ring_nf

/-- Euler's transformation at `z⁻¹`: the second expression of `w₅`, DLMF 15.10.15. -/
private theorem euler_w5 (hz : z.im ≠ 0) (a b c : ℂ) :
    exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
        regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ =
      (1 - z) ^ (c - a - b) * (exp (Real.sign z.im * ((c - b) * π * I)) * z ^ (-(c - b)) *
        regularizedGaussHypergeometric (c - b) (1 - b) (a - b + 1) z⁻¹) := by
  rw [regularizedGaussHypergeometric_euler, show a - b + 1 - a = 1 - b by ring,
    show a - b + 1 - (a - c + 1) = c - b by ring, show 1 - b - (a - c + 1) = c - a - b by ring,
    regularizedGaussHypergeometric_comm (1 - b), ← mul_assoc,
    phase_mul_cpow_mul_one_sub_inv_cpow hz, mul_assoc]

/-- The regularized form of **DLMF 15.10.28** off the real axis, `w₄` in terms of `w₅` and `w₆`. -/
theorem regularizedGaussHypergeometric_w4_eq_w5_w6 (a b c : ℂ) (hz : z.im ≠ 0) :
    sin (π * (b - a)) / π * ((1 - z) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) =
      exp (Real.sign z.im * ((b - c) * π * I)) * (Gamma (1 - a) * Gamma (c - a))⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) -
        exp (Real.sign z.im * ((a - c) * π * I)) * (Gamma (1 - b) * Gamma (c - b))⁻¹ *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  have h := regularizedGaussHypergeometric_w3_eq_w5_w6 (c - b) (c - a) c (z := z)
    (mem_slitPlane_iff.mpr (.inr (by simpa using hz)))
  simp only [show c - b + (c - a) - c + 1 = c - a - b + 1 by ring,
    show c - a - (c - b) = b - a by ring, show c - b - (c - a) = a - b by ring,
    show c - a - c + 1 = 1 - a by ring, show c - b - c + 1 = 1 - b by ring,
    neg_sub c, regularizedGaussHypergeometric_comm (c - b) (c - a)] at h
  rw [euler_w5 hz a b c, euler_w5 hz b a c, sub_right_comm c b a, neg_sub, neg_sub]
  linear_combination (1 - z) ^ (c - a - b) * h

/-- The regularized form of **DLMF 15.10.19** off the real axis, `w₅` in terms of `w₁` and `w₂`. -/
theorem regularizedGaussHypergeometric_w5_eq_w1_w2 (a b c : ℂ) (hz : z.im ≠ 0) :
    sin (π * c) / π * (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
        regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) =
      (Gamma (a - c + 1) * Gamma (1 - b))⁻¹ * regularizedGaussHypergeometric a b c z -
        exp (Real.sign z.im * ((c - 1) * π * I)) * (Gamma a * Gamma (c - b))⁻¹ *
          (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  have hz' : -z ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hz))
  have hne := slitPlane_ne_zero hz'
  have h := regularizedGaussHypergeometric_connection_infty a (a - c + 1) (a - b + 1) (z := z⁻¹)
    (by rwa [← inv_neg, inv_mem_slitPlane_iff])
  have hpow (x : ℂ) : (-z)⁻¹ ^ (-x) = (-z) ^ x := by
    rw [inv_cpow _ _ (slitPlane_arg_ne_pi hz'), ← cpow_neg, neg_neg]
  simp only [show a - c + 1 - a = 1 - c by ring, show a - b + 1 - a = 1 - b by ring,
    show a - b + 1 - (a - c + 1) = c - b by ring, show a - (a - b + 1) + 1 = b by ring,
    show a - (a - c + 1) + 1 = c by ring, show a - c + 1 - (a - b + 1) + 1 = b - c + 1 by ring,
    show 1 - c + 1 = 2 - c by ring, inv_inv, ← inv_neg, hpow, mul_one_sub, sin_pi_sub] at h
  have h₁ : (-z) ^ (-a) * (-z) ^ a = 1 := by rw [← cpow_add _ _ hne, neg_add_cancel, cpow_zero]
  have h₂ : (-z) ^ (-a) * (-z) ^ (a - c + 1) =
      exp (Real.sign z.im * ((c - 1) * π * I)) * z ^ (1 - c) := by
    rw [← cpow_add _ _ hne, ← neg_sub c 1, exp_sign_im_mul_cpow_neg hz]
    ring_nf
  rw [exp_sign_im_mul_cpow_neg hz]
  linear_combination (-z) ^ (-a) * h +
    (Gamma (a - c + 1) * Gamma (1 - b))⁻¹ * regularizedGaussHypergeometric a b c z * h₁ -
    (Gamma a * Gamma (c - b))⁻¹ *
      regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z * h₂

/-- The regularized form of **DLMF 15.10.23** off the real axis, `w₅` in terms of `w₃` and `w₄`. -/
theorem regularizedGaussHypergeometric_w5_eq_w3_w4 (a b c : ℂ) (hz : z.im ≠ 0) :
    sin (π * (c - a - b)) / π * (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
        regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) =
      exp (Real.sign z.im * (a * π * I)) * (Gamma (1 - b) * Gamma (c - b))⁻¹ *
          regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) -
        exp (Real.sign z.im * ((c - b) * π * I)) * (Gamma a * Gamma (a - c + 1))⁻¹ *
          ((1 - z) ^ (c - a - b) *
            regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  have hz₀ : z ∈ slitPlane := mem_slitPlane_iff.mpr (.inr hz)
  have hz' : -z ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hz))
  have hne := slitPlane_ne_zero hz₀
  have h := regularizedGaussHypergeometric_connection_one_sub_inv a (a - c + 1) (a - b + 1)
    (z := z⁻¹) (inv_mem_slitPlane_iff.mpr hz₀) (one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane hz')
  have hpow (x : ℂ) : z⁻¹ ^ (-x) = z ^ x := by
    rw [inv_cpow _ _ (slitPlane_arg_ne_pi hz₀), ← cpow_neg, neg_neg]
  simp only [show a - b + 1 - a = 1 - b by ring, show a - b + 1 - (a - c + 1) = c - b by ring,
    show 1 - b - (a - c + 1) = c - a - b by ring, show -(1 - b) + 1 = b by ring,
    show a + (a - c + 1) - (a - b + 1) + 1 = a + b - c + 1 by ring,
    show a - (a - b + 1) = -(1 - b) by ring, inv_inv, hpow,
    regularizedGaussHypergeometric_comm (1 - b)] at h
  have h₁ : z ^ (-a) * z ^ a = 1 := by rw [← cpow_add _ _ hne, neg_add_cancel, cpow_zero]
  have h₂ : exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
        ((1 - z⁻¹) ^ (c - a - b) * z ^ (1 - b)) =
      exp (Real.sign z.im * ((c - b) * π * I)) * (z ^ (1 - c) * (1 - z) ^ (c - a - b)) := by
    have h₃ : z ^ (-(c - b)) * z ^ (1 - b) = z ^ (1 - c) := by
      rw [← cpow_add _ _ hne]
      ring_nf
    rw [← mul_assoc, phase_mul_cpow_mul_one_sub_inv_cpow hz, ← h₃]
    ring
  rw [euler_w4]
  linear_combination exp (Real.sign z.im * (a * π * I)) * z ^ (-a) * h +
    exp (Real.sign z.im * (a * π * I)) * (Gamma (1 - b) * Gamma (c - b))⁻¹ *
      regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) * h₁ -
    (Gamma a * Gamma (a - c + 1))⁻¹ *
      regularizedGaussHypergeometric (1 - a) (1 - b) (c - a - b + 1) (1 - z) * h₂

/-- The formula **DLMF 15.10.29** for `c` not an integer, by elimination of `w₂` from the formulas
for `w₃` and `w₅`. -/
private theorem eq_w3_w5_of_ne_intCast (hz : z.im ≠ 0) (a b : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    (Gamma (a - c + 1))⁻¹ * regularizedGaussHypergeometric a b c z =
      exp (Real.sign z.im * (b * π * I)) * (Gamma (c - b))⁻¹ *
          regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((b - c) * π * I)) * (Gamma b)⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : sin (π * c) / π ≠ 0 := div_ne_zero (sin_pi_mul_ne_zero
    (mem_integerComplement_of_forall_ne_intCast hc)) hπ
  have h₃ := regularizedGaussHypergeometric_w3_eq_w1_w2 a b c (z := z)
    (mem_slitPlane_iff.mpr (.inr hz)) (mem_slitPlane_iff.mpr (.inr (by simpa using hz)))
  have h₅ := regularizedGaussHypergeometric_w5_eq_w1_w2 a b c hz
  have hΓ₁ := inv_Gamma_mul_inv_Gamma_one_sub (c - b)
  have hΓ₂ := inv_Gamma_mul_inv_Gamma_one_sub b
  rw [show 1 - (c - b) = b - c + 1 by ring] at hΓ₁
  obtain ⟨s, hσ⟩ : ∃ s : ℤˣ, (Real.sign z.im : ℂ) = -(s : ℂ) := by
    rcases hz.lt_or_gt with h | h
    · exact ⟨1, by simp [Real.sign_of_neg h]⟩
    · exact ⟨-1, by simp [Real.sign_of_pos h]⟩
  -- the coefficient of `w₁`
  have h₁ : exp (Real.sign z.im * (b * π * I)) * sin (π * (c - b)) +
      exp (Real.sign z.im * ((b - c) * π * I)) * sin (π * b) = sin (π * c) := by
    rw [hσ, ← exp_mul_sin_add_exp_mul_sin b c s]
    ring_nf
  -- the coefficient of `w₂`
  have h₂ : exp (Real.sign z.im * ((b - c) * π * I)) * exp (Real.sign z.im * ((c - 1) * π * I)) =
      -exp (Real.sign z.im * (b * π * I)) := by
    rw [← phase_add, hσ, ← exp_add_units_mul_pi_mul_I _ s]
    ring_nf
  refine mul_left_cancel₀ hs ?_
  rw [← inv_mul_eq_div] at hΓ₁ hΓ₂ hs ⊢
  linear_combination
    -exp (Real.sign z.im * (b * π * I)) * (Gamma (c - b))⁻¹ * h₃ -
      exp (Real.sign z.im * ((b - c) * π * I)) * (Gamma b)⁻¹ * h₅ -
      (Gamma (a - c + 1))⁻¹ * regularizedGaussHypergeometric a b c z *
        (exp (Real.sign z.im * (b * π * I)) * hΓ₁ +
          exp (Real.sign z.im * ((b - c) * π * I)) * hΓ₂ + (π : ℂ)⁻¹ * h₁) +
      (Gamma a * Gamma b * Gamma (c - b))⁻¹ *
        (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) * h₂

/-- The regularized form of **DLMF 15.10.29** off the real axis, relating `w₁`, `w₃` and `w₅`. -/
theorem regularizedGaussHypergeometric_eq_w3_w5 (a b c : ℂ) (hz : z.im ≠ 0) :
    (Gamma (a - c + 1))⁻¹ * regularizedGaussHypergeometric a b c z =
      exp (Real.sign z.im * (b * π * I)) * (Gamma (c - b))⁻¹ *
          regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((b - c) * π * I)) * (Gamma b)⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have hΓ {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun x => (Gamma (f x))⁻¹ :=
    differentiable_one_div_Gamma.comp hf
  have hL : Differentiable ℂ fun x =>
      (Gamma (a - x + 1))⁻¹ * regularizedGaussHypergeometric a b x z :=
    (hΓ (by fun_prop)).mul
      (.regularizedGaussHypergeometric (by fun_prop) (by fun_prop) (by fun_prop) z)
  have hR : Differentiable ℂ fun x => exp (Real.sign z.im * (b * π * I)) * (Gamma (x - b))⁻¹ *
        regularizedGaussHypergeometric a b (a + b - x + 1) (1 - z) +
      exp (Real.sign z.im * ((b - x) * π * I)) * (Gamma b)⁻¹ *
        (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
          regularizedGaussHypergeometric a (a - x + 1) (a - b + 1) z⁻¹) :=
    (((hΓ (by fun_prop)).const_mul _).mul (.regularizedGaussHypergeometric (by fun_prop)
      (by fun_prop) (by fun_prop) _)).add (.mul (by fun_prop) (.const_mul
        (.regularizedGaussHypergeometric (by fun_prop) (by fun_prop) (by fun_prop) _) _))
  exact congrFun (eq_of_forall_ne_intCast hL.continuous hR.continuous
    fun x hx => eq_w3_w5_of_ne_intCast hz a b hx) c

/-- The regularized form of **DLMF 15.10.31** off the real axis, relating `w₁`, `w₄` and `w₅`. -/
theorem regularizedGaussHypergeometric_eq_w4_w5 (a b c : ℂ) (hz : z.im ≠ 0) :
    (Gamma (1 - b))⁻¹ * regularizedGaussHypergeometric a b c z =
      exp (Real.sign z.im * ((c - a) * π * I)) * (Gamma a)⁻¹ * ((1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        exp (Real.sign z.im * (-a * π * I)) * (Gamma (c - a))⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have h := regularizedGaussHypergeometric_eq_w3_w5 (c - b) (c - a) c hz
  simp only [show c - b - c + 1 = 1 - b by ring, sub_sub_cancel,
    show c - b + (c - a) - c + 1 = c - a - b + 1 by ring, show c - a - c = -a by ring,
    show c - b - (c - a) = a - b by ring, regularizedGaussHypergeometric_comm (c - b) (c - a)] at h
  rw [euler_w5 hz a b c, regularizedGaussHypergeometric_euler a b c z]
  linear_combination (1 - z) ^ (c - a - b) * h

/-- The regularized form of **DLMF 15.10.33** off the real axis, relating `w₂`, `w₃` and `w₅`. -/
theorem regularizedGaussHypergeometric_w2_eq_w3_w5 (a b c : ℂ) (hz : z.im ≠ 0) :
    (Gamma a)⁻¹ *
        (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) =
      exp (Real.sign z.im * ((b - c + 1) * π * I)) * (Gamma (1 - b))⁻¹ *
          regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((b - c) * π * I)) * (Gamma (b - c + 1))⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have hz₀ : z ≠ 0 := fun h => hz (by rw [h, zero_im])
  have h := regularizedGaussHypergeometric_eq_w3_w5 (a - c + 1) (b - c + 1) (2 - c) hz
  have hE := phase_add (Real.sign z.im) (b - 1) (1 - c)
  simp only [show a - c + 1 - (2 - c) + 1 = a by ring, show 2 - c - (b - c + 1) = 1 - b by ring,
    show a - c + 1 + (b - c + 1) - (2 - c) + 1 = a + b - c + 1 by ring,
    show b - c + 1 - (2 - c) = b - 1 by ring, show a - c + 1 - (b - c + 1) = a - b by ring,
    regularizedGaussHypergeometric_comm (a - c + 1) a] at h
  rw [sub_add_sub_cancel] at hE
  rw [euler_w3]
  linear_combination z ^ (1 - c) * h + exp (Real.sign z.im * ((b - 1) * π * I)) *
      (Gamma (b - c + 1))⁻¹ * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ *
      cpow_mul_phase hz₀ a c -
    (Gamma (b - c + 1))⁻¹ * (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
      regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) * hE

/-- The regularized form of **DLMF 15.10.35** off the real axis, relating `w₂`, `w₄` and `w₅`. -/
theorem regularizedGaussHypergeometric_w2_eq_w4_w5 (a b c : ℂ) (hz : z.im ≠ 0) :
    (Gamma (c - b))⁻¹ *
        (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) =
      exp (Real.sign z.im * ((1 - a) * π * I)) * (Gamma (a - c + 1))⁻¹ * ((1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        exp (Real.sign z.im * (-a * π * I)) * (Gamma (1 - a))⁻¹ *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have h := regularizedGaussHypergeometric_w2_eq_w3_w5 (c - b) (c - a) c hz
  simp only [show c - b - c + 1 = 1 - b by ring, show -a + 1 = 1 - a by ring,
    show 1 - (c - a) = a - c + 1 by ring, show c - b + (c - a) - c + 1 = c - a - b + 1 by ring,
    show c - a - c = -a by ring, show c - b - (c - a) = a - b by ring,
    regularizedGaussHypergeometric_comm (c - b) (c - a),
    regularizedGaussHypergeometric_comm (1 - b)] at h
  rw [euler_w5 hz a b c, euler_w2]
  linear_combination (1 - z) ^ (c - a - b) * h

/-! ### The connection formulas -/

/-- The Gamma functions of the coefficients in a relation between `F` and two other solutions, from
the regularized relation with the factor `sin (π s) / π`. -/
private theorem eq_Gamma_add_Gamma {s t u v S X Y Z α β : ℂ} (hs : ∀ n : ℤ, s ≠ n)
    (ht : t = 1 - s) (hu : u = -s) (hv : v = s + 1) (hS : sin (π * s) = S)
    (h : S / π * X = α * Y - β * Z) (C : ℂ) :
    C * X = C * Gamma s * α * (Gamma t * Y) + C * Gamma u * β * (Gamma v * Z) := by
  subst ht hu hv hS
  have hS : sin (π * s) / π * (π / sin (π * s)) = 1 := by
    rw [← inv_div (π : ℂ), inv_mul_cancel₀ (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      (sin_pi_mul_ne_zero (mem_integerComplement_of_forall_ne_intCast hs)))]
  have h₁ := Gamma_mul_Gamma_one_sub s
  have h₂ := Gamma_mul_Gamma_one_sub (-s)
  rw [sub_neg_eq_add, add_comm 1 s, mul_neg, sin_neg, div_neg] at h₂
  linear_combination -C * X * hS + C * (π / sin (π * s)) * h - C * α * Y * h₁ - C * β * Z * h₂

/-- The case of `eq_Gamma_add_Gamma` for a relation to the solutions at `0`. -/
private theorem eq_zero_solutions {X Y Z α β : ℂ} (hc : ∀ n : ℤ, c ≠ n)
    (h : sin (π * c) / π * X = α * Y - β * Z) (C : ℂ) :
    C * X = C * Gamma (1 - c) * α * (Gamma c * Y) + C * Gamma (c - 1) * β * (Gamma (2 - c) * Z) :=
  eq_Gamma_add_Gamma (fun n hn => hc (1 - n) (by push_cast; linear_combination -hn)) (by ring)
    (by ring) (by ring) (by rw [mul_one_sub, sin_pi_sub]) h C

/-- The case of `eq_Gamma_add_Gamma` for a relation to the solutions at `1`. -/
private theorem eq_one_solutions {X Y Z α β : ℂ} (he : ∀ n : ℤ, c - a - b ≠ n)
    (h : sin (π * (c - a - b)) / π * X = α * Y - β * Z) (C : ℂ) :
    C * X = C * Gamma (c - a - b) * α * (Gamma (a + b - c + 1) * Y) +
      C * Gamma (a + b - c) * β * (Gamma (c - a - b + 1) * Z) :=
  eq_Gamma_add_Gamma he (by ring) (by ring) rfl rfl h C

/-- The case of `eq_Gamma_add_Gamma` for a relation to the solutions at `∞`. -/
private theorem eq_infty_solutions {X Y Z α β : ℂ} (hab : ∀ n : ℤ, a - b ≠ n)
    (h : sin (π * (b - a)) / π * X = α * Y - β * Z) (C : ℂ) :
    C * X = C * Gamma (b - a) * α * (Gamma (a - b + 1) * Y) +
      C * Gamma (a - b) * β * (Gamma (b - a + 1) * Z) :=
  eq_Gamma_add_Gamma (fun n hn => hab (-n) (by push_cast; linear_combination -hn)) (by ring)
    (by ring) rfl rfl h C

/-- The Gamma functions of the coefficients in a relation between three solutions, from the
regularized relation. -/
private theorem eq_Gamma_add_Gamma_of_inv {p d e X Y Z α β : ℂ} (hp : ∀ k : ℕ, p ≠ -k)
    (hd : ∀ k : ℕ, d ≠ -k) (he : ∀ k : ℕ, e ≠ -k) (h : (Gamma p)⁻¹ * X = α * Y + β * Z) (C : ℂ) :
    C * X = α * C * Gamma p / Gamma d * (Gamma d * Y) +
      β * C * Gamma p / Gamma e * (Gamma e * Z) := by
  rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (Gamma_ne_zero hd),
    div_mul_cancel₀ _ (Gamma_ne_zero he)]
  linear_combination C * Gamma p * h - C * X * inv_mul_cancel₀ (Gamma_ne_zero hp)

/-- **DLMF 15.10.17**: `w₃` in terms of `w₁` and `w₂`. -/
theorem gaussHypergeometric_w3_eq_w1_w2 (hc : ∀ n : ℤ, c ≠ n) (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b (a + b - c + 1) (1 - z) =
      Gamma (1 - c) * Gamma (a + b - c + 1) / (Gamma (a - c + 1) * Gamma (b - c + 1)) *
          gaussHypergeometric a b c z +
        Gamma (c - 1) * Gamma (a + b - c + 1) / (Gamma a * Gamma b) *
          (z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  have h := eq_zero_solutions hc
    (regularizedGaussHypergeometric_w3_eq_w1_w2 a b c hz₀ hz₁) (Gamma (a + b - c + 1))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.18**: `w₄` in terms of `w₁` and `w₂`. -/
theorem gaussHypergeometric_w4_eq_w1_w2 (hc : ∀ n : ℤ, c ≠ n) (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    (1 - z) ^ (c - a - b) *
        gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
      Gamma (1 - c) * Gamma (c - a - b + 1) / (Gamma (1 - a) * Gamma (1 - b)) *
          gaussHypergeometric a b c z +
        Gamma (c - 1) * Gamma (c - a - b + 1) / (Gamma (c - a) * Gamma (c - b)) *
          (z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  have h := eq_zero_solutions hc
    (regularizedGaussHypergeometric_w4_eq_w1_w2 a b c hz₀ hz₁) (Gamma (c - a - b + 1))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.19** off the real axis: `w₅` in terms of `w₁` and `w₂`. -/
theorem gaussHypergeometric_w5_eq_w1_w2 (hc : ∀ n : ℤ, c ≠ n) (hz : z.im ≠ 0) :
    exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
        gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ =
      Gamma (1 - c) * Gamma (a - b + 1) / (Gamma (a - c + 1) * Gamma (1 - b)) *
          gaussHypergeometric a b c z +
        exp (Real.sign z.im * ((c - 1) * π * I)) * Gamma (c - 1) * Gamma (a - b + 1) /
            (Gamma a * Gamma (c - b)) *
          (z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  have h := eq_zero_solutions hc
    (regularizedGaussHypergeometric_w5_eq_w1_w2 a b c hz) (Gamma (a - b + 1))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.20** off the real axis: `w₆` in terms of `w₁` and `w₂`. This is
**DLMF 15.10.19** with `a` and `b` interchanged. -/
theorem gaussHypergeometric_w6_eq_w1_w2 (hc : ∀ n : ℤ, c ≠ n) (hz : z.im ≠ 0) :
    exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
        gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹ =
      Gamma (1 - c) * Gamma (b - a + 1) / (Gamma (b - c + 1) * Gamma (1 - a)) *
          gaussHypergeometric a b c z +
        exp (Real.sign z.im * ((c - 1) * π * I)) * Gamma (c - 1) * Gamma (b - a + 1) /
            (Gamma b * Gamma (c - a)) *
          (z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  simpa only [gaussHypergeometric_def, regularizedGaussHypergeometric_comm b a,
    regularizedGaussHypergeometric_comm (b - c + 1) (a - c + 1)] using
    gaussHypergeometric_w5_eq_w1_w2 (a := b) (b := a) (c := c) hc hz

/-- **DLMF 15.10.21**: `w₁` in terms of `w₃` and `w₄`. -/
theorem gaussHypergeometric_eq_w3_w4 (he : ∀ n : ℤ, c - a - b ≠ n) (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b c z =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        Gamma c * Gamma (a + b - c) / (Gamma a * Gamma b) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  have h := eq_one_solutions he
    (regularizedGaussHypergeometric_connection_one a b c hz₀ hz₁) (Gamma c)
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.22**: `w₂` in terms of `w₃` and `w₄`. -/
theorem gaussHypergeometric_w2_eq_w3_w4 (he : ∀ n : ℤ, c - a - b ≠ n) (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
      Gamma (2 - c) * Gamma (c - a - b) / (Gamma (1 - a) * Gamma (1 - b)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        Gamma (2 - c) * Gamma (a + b - c) / (Gamma (a - c + 1) * Gamma (b - c + 1)) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  have h := eq_one_solutions he
    (regularizedGaussHypergeometric_w2_eq_w3_w4 a b c hz₀ hz₁) (Gamma (2 - c))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.23** off the real axis: `w₅` in terms of `w₃` and `w₄`. -/
theorem gaussHypergeometric_w5_eq_w3_w4 (he : ∀ n : ℤ, c - a - b ≠ n) (hz : z.im ≠ 0) :
    exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
        gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ =
      exp (Real.sign z.im * (a * π * I)) * Gamma (a - b + 1) * Gamma (c - a - b) /
            (Gamma (1 - b) * Gamma (c - b)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((c - b) * π * I)) * Gamma (a - b + 1) * Gamma (a + b - c) /
            (Gamma a * Gamma (a - c + 1)) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  have h := eq_one_solutions he
    (regularizedGaussHypergeometric_w5_eq_w3_w4 a b c hz) (Gamma (a - b + 1))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.24** off the real axis: `w₆` in terms of `w₃` and `w₄`. This is
**DLMF 15.10.23** with `a` and `b` interchanged. -/
theorem gaussHypergeometric_w6_eq_w3_w4 (he : ∀ n : ℤ, c - a - b ≠ n) (hz : z.im ≠ 0) :
    exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
        gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹ =
      exp (Real.sign z.im * (b * π * I)) * Gamma (b - a + 1) * Gamma (c - a - b) /
            (Gamma (1 - a) * Gamma (c - a)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((c - a) * π * I)) * Gamma (b - a + 1) * Gamma (a + b - c) /
            (Gamma b * Gamma (b - c + 1)) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  simpa only [gaussHypergeometric_def, add_comm b a, sub_right_comm c b a,
    regularizedGaussHypergeometric_comm b a,
    regularizedGaussHypergeometric_comm (c - b) (c - a)] using
    gaussHypergeometric_w5_eq_w3_w4 (a := b) (b := a) (c := c) (by rwa [sub_right_comm]) hz

/-- **DLMF 15.10.25** off the real axis: `w₁` in terms of `w₅` and `w₆`. -/
theorem gaussHypergeometric_eq_w5_w6 (hab : ∀ n : ℤ, a - b ≠ n) (hz : z.im ≠ 0) :
    gaussHypergeometric a b c z =
      Gamma c * Gamma (b - a) / (Gamma b * Gamma (c - a)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) +
        Gamma c * Gamma (a - b) / (Gamma a * Gamma (c - b)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  have h := eq_infty_solutions hab (regularizedGaussHypergeometric_eq_w5_w6 a b c hz) (Gamma c)
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.25** on the upper half-plane, as printed. -/
theorem gaussHypergeometric_eq_w5_w6_of_im_pos (hab : ∀ n : ℤ, a - b ≠ n) (hz : 0 < z.im) :
    gaussHypergeometric a b c z =
      Gamma c * Gamma (b - a) / (Gamma b * Gamma (c - a)) *
          (exp (a * π * I) * z ^ (-a) * gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) +
        Gamma c * Gamma (a - b) / (Gamma a * Gamma (c - b)) *
          (exp (b * π * I) * z ^ (-b) * gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  simpa only [Real.sign_of_pos hz, ofReal_one, one_mul] using
    gaussHypergeometric_eq_w5_w6 (c := c) hab hz.ne'

/-- The counterpart of **DLMF 15.10.25** on the lower half-plane, with `i` replaced by `-i`. -/
theorem gaussHypergeometric_eq_w5_w6_of_im_neg (hab : ∀ n : ℤ, a - b ≠ n) (hz : z.im < 0) :
    gaussHypergeometric a b c z =
      Gamma c * Gamma (b - a) / (Gamma b * Gamma (c - a)) *
          (exp (-(a * π * I)) * z ^ (-a) * gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) +
        Gamma c * Gamma (a - b) / (Gamma a * Gamma (c - b)) *
          (exp (-(b * π * I)) * z ^ (-b) * gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  simpa only [Real.sign_of_neg hz, ofReal_neg, ofReal_one, neg_one_mul] using
    gaussHypergeometric_eq_w5_w6 (c := c) hab hz.ne

/-- **DLMF 15.10.26** off the real axis: `w₂` in terms of `w₅` and `w₆`. -/
theorem gaussHypergeometric_w2_eq_w5_w6 (hab : ∀ n : ℤ, a - b ≠ n) (hz : z.im ≠ 0) :
    z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
      exp (Real.sign z.im * ((1 - c) * π * I)) * Gamma (2 - c) * Gamma (b - a) /
            (Gamma (1 - a) * Gamma (b - c + 1)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) +
        exp (Real.sign z.im * ((1 - c) * π * I)) * Gamma (2 - c) * Gamma (a - b) /
            (Gamma (1 - b) * Gamma (a - c + 1)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  have h := eq_infty_solutions hab
    (regularizedGaussHypergeometric_w2_eq_w5_w6 a b c hz) (Gamma (2 - c))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.27** off the half-line `(-∞, 1]`: `w₃` in terms of `w₅` and `w₆`. The phase factors
cancel, and for real `z > 1` they are `1`. -/
theorem gaussHypergeometric_w3_eq_w5_w6 (hab : ∀ n : ℤ, a - b ≠ n) (hz : z - 1 ∈ slitPlane) :
    gaussHypergeometric a b (a + b - c + 1) (1 - z) =
      exp (Real.sign z.im * (-a * π * I)) * Gamma (a + b - c + 1) * Gamma (b - a) /
            (Gamma b * Gamma (b - c + 1)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) +
        exp (Real.sign z.im * (-b * π * I)) * Gamma (a + b - c + 1) * Gamma (a - b) /
            (Gamma a * Gamma (a - c + 1)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  have h := eq_infty_solutions hab
    (regularizedGaussHypergeometric_w3_eq_w5_w6 a b c hz) (Gamma (a + b - c + 1))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.28** off the real axis: `w₄` in terms of `w₅` and `w₆`. -/
theorem gaussHypergeometric_w4_eq_w5_w6 (hab : ∀ n : ℤ, a - b ≠ n) (hz : z.im ≠ 0) :
    (1 - z) ^ (c - a - b) *
        gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
      exp (Real.sign z.im * ((b - c) * π * I)) * Gamma (c - a - b + 1) * Gamma (b - a) /
            (Gamma (1 - a) * Gamma (c - a)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) +
        exp (Real.sign z.im * ((a - c) * π * I)) * Gamma (c - a - b + 1) * Gamma (a - b) /
            (Gamma (1 - b) * Gamma (c - b)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  have h := eq_infty_solutions hab
    (regularizedGaussHypergeometric_w4_eq_w5_w6 a b c hz) (Gamma (c - a - b + 1))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.29** off the real axis: `w₁` in terms of `w₃` and `w₅`. -/
theorem gaussHypergeometric_eq_w3_w5 (hp : ∀ k : ℕ, a - c + 1 ≠ -k)
    (h₃ : ∀ k : ℕ, a + b - c + 1 ≠ -k) (h₅ : ∀ k : ℕ, a - b + 1 ≠ -k) (hz : z.im ≠ 0) :
    gaussHypergeometric a b c z =
      exp (Real.sign z.im * (b * π * I)) * Gamma c * Gamma (a - c + 1) /
            (Gamma (a + b - c + 1) * Gamma (c - b)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((b - c) * π * I)) * Gamma c * Gamma (a - c + 1) /
            (Gamma b * Gamma (a - b + 1)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have h := eq_Gamma_add_Gamma_of_inv hp h₃ h₅
    (regularizedGaussHypergeometric_eq_w3_w5 a b c hz) (Gamma c)
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.30** off the real axis: `w₁` in terms of `w₃` and `w₆`. This is
**DLMF 15.10.29** with `a` and `b` interchanged. -/
theorem gaussHypergeometric_eq_w3_w6 (hp : ∀ k : ℕ, b - c + 1 ≠ -k)
    (h₃ : ∀ k : ℕ, a + b - c + 1 ≠ -k) (h₆ : ∀ k : ℕ, b - a + 1 ≠ -k) (hz : z.im ≠ 0) :
    gaussHypergeometric a b c z =
      exp (Real.sign z.im * (a * π * I)) * Gamma c * Gamma (b - c + 1) /
            (Gamma (a + b - c + 1) * Gamma (c - a)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((a - c) * π * I)) * Gamma c * Gamma (b - c + 1) /
            (Gamma a * Gamma (b - a + 1)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  simpa only [gaussHypergeometric_def, add_comm b a, regularizedGaussHypergeometric_comm b a] using
    gaussHypergeometric_eq_w3_w5 (a := b) (b := a) (c := c) hp (by rwa [add_comm b a]) h₆ hz

/-- **DLMF 15.10.31** off the real axis: `w₁` in terms of `w₄` and `w₅`. -/
theorem gaussHypergeometric_eq_w4_w5 (hp : ∀ k : ℕ, 1 - b ≠ -k) (h₄ : ∀ k : ℕ, c - a - b + 1 ≠ -k)
    (h₅ : ∀ k : ℕ, a - b + 1 ≠ -k) (hz : z.im ≠ 0) :
    gaussHypergeometric a b c z =
      exp (Real.sign z.im * ((c - a) * π * I)) * Gamma c * Gamma (1 - b) /
            (Gamma a * Gamma (c - a - b + 1)) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        exp (Real.sign z.im * (-a * π * I)) * Gamma c * Gamma (1 - b) /
            (Gamma (a - b + 1) * Gamma (c - a)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have h := eq_Gamma_add_Gamma_of_inv hp h₄ h₅
    (regularizedGaussHypergeometric_eq_w4_w5 a b c hz) (Gamma c)
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.32** off the real axis: `w₁` in terms of `w₄` and `w₆`. This is
**DLMF 15.10.31** with `a` and `b` interchanged. -/
theorem gaussHypergeometric_eq_w4_w6 (hp : ∀ k : ℕ, 1 - a ≠ -k) (h₄ : ∀ k : ℕ, c - a - b + 1 ≠ -k)
    (h₆ : ∀ k : ℕ, b - a + 1 ≠ -k) (hz : z.im ≠ 0) :
    gaussHypergeometric a b c z =
      exp (Real.sign z.im * ((c - b) * π * I)) * Gamma c * Gamma (1 - a) /
            (Gamma b * Gamma (c - a - b + 1)) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        exp (Real.sign z.im * (-b * π * I)) * Gamma c * Gamma (1 - a) /
            (Gamma (b - a + 1) * Gamma (c - b)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  simpa only [gaussHypergeometric_def, sub_right_comm c b a,
    regularizedGaussHypergeometric_comm b a,
    regularizedGaussHypergeometric_comm (c - b) (c - a)] using
    gaussHypergeometric_eq_w4_w5 (a := b) (b := a) (c := c) hp (by rwa [sub_right_comm c b a]) h₆ hz

/-- **DLMF 15.10.33** off the real axis: `w₂` in terms of `w₃` and `w₅`. -/
theorem gaussHypergeometric_w2_eq_w3_w5 (hp : ∀ k : ℕ, a ≠ -k) (h₃ : ∀ k : ℕ, a + b - c + 1 ≠ -k)
    (h₅ : ∀ k : ℕ, a - b + 1 ≠ -k) (hz : z.im ≠ 0) :
    z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
      exp (Real.sign z.im * ((b - c + 1) * π * I)) * Gamma (2 - c) * Gamma a /
            (Gamma (a + b - c + 1) * Gamma (1 - b)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((b - c) * π * I)) * Gamma (2 - c) * Gamma a /
            (Gamma (a - b + 1) * Gamma (b - c + 1)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have h := eq_Gamma_add_Gamma_of_inv hp h₃ h₅
    (regularizedGaussHypergeometric_w2_eq_w3_w5 a b c hz) (Gamma (2 - c))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.34** off the real axis: `w₂` in terms of `w₃` and `w₆`. This is
**DLMF 15.10.33** with `a` and `b` interchanged. -/
theorem gaussHypergeometric_w2_eq_w3_w6 (hp : ∀ k : ℕ, b ≠ -k) (h₃ : ∀ k : ℕ, a + b - c + 1 ≠ -k)
    (h₆ : ∀ k : ℕ, b - a + 1 ≠ -k) (hz : z.im ≠ 0) :
    z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
      exp (Real.sign z.im * ((a - c + 1) * π * I)) * Gamma (2 - c) * Gamma b /
            (Gamma (a + b - c + 1) * Gamma (1 - a)) *
          gaussHypergeometric a b (a + b - c + 1) (1 - z) +
        exp (Real.sign z.im * ((a - c) * π * I)) * Gamma (2 - c) * Gamma b /
            (Gamma (b - a + 1) * Gamma (a - c + 1)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  simpa only [gaussHypergeometric_def, add_comm b a, regularizedGaussHypergeometric_comm b a,
    regularizedGaussHypergeometric_comm (b - c + 1) (a - c + 1)] using
    gaussHypergeometric_w2_eq_w3_w5 (a := b) (b := a) (c := c) hp (by rwa [add_comm b a]) h₆ hz

/-- **DLMF 15.10.35** off the real axis: `w₂` in terms of `w₄` and `w₅`. -/
theorem gaussHypergeometric_w2_eq_w4_w5 (hp : ∀ k : ℕ, c - b ≠ -k)
    (h₄ : ∀ k : ℕ, c - a - b + 1 ≠ -k) (h₅ : ∀ k : ℕ, a - b + 1 ≠ -k) (hz : z.im ≠ 0) :
    z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
      exp (Real.sign z.im * ((1 - a) * π * I)) * Gamma (2 - c) * Gamma (c - b) /
            (Gamma (c - a - b + 1) * Gamma (a - c + 1)) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        exp (Real.sign z.im * (-a * π * I)) * Gamma (2 - c) * Gamma (c - b) /
            (Gamma (a - b + 1) * Gamma (1 - a)) *
          (exp (Real.sign z.im * (a * π * I)) * z ^ (-a) *
            gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) := by
  have h := eq_Gamma_add_Gamma_of_inv hp h₄ h₅
    (regularizedGaussHypergeometric_w2_eq_w4_w5 a b c hz) (Gamma (2 - c))
  simp only [gaussHypergeometric_def]
  linear_combination h

/-- **DLMF 15.10.36** off the real axis: `w₂` in terms of `w₄` and `w₆`. This is
**DLMF 15.10.35** with `a` and `b` interchanged. -/
theorem gaussHypergeometric_w2_eq_w4_w6 (hp : ∀ k : ℕ, c - a ≠ -k)
    (h₄ : ∀ k : ℕ, c - a - b + 1 ≠ -k) (h₆ : ∀ k : ℕ, b - a + 1 ≠ -k) (hz : z.im ≠ 0) :
    z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
      exp (Real.sign z.im * ((1 - b) * π * I)) * Gamma (2 - c) * Gamma (c - a) /
            (Gamma (c - a - b + 1) * Gamma (b - c + 1)) *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        exp (Real.sign z.im * (-b * π * I)) * Gamma (2 - c) * Gamma (c - a) /
            (Gamma (b - a + 1) * Gamma (1 - b)) *
          (exp (Real.sign z.im * (b * π * I)) * z ^ (-b) *
            gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  simpa only [gaussHypergeometric_def, sub_right_comm c b a,
    regularizedGaussHypergeometric_comm (c - b) (c - a),
    regularizedGaussHypergeometric_comm (b - c + 1) (a - c + 1)] using
    gaussHypergeometric_w2_eq_w4_w5 (a := b) (b := a) (c := c) hp
      (by rwa [sub_right_comm c b a]) h₆ hz

end Complex
