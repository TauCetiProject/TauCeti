/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument

/-!
# Spherical Bessel functions

The spherical Bessel functions and the modified spherical Bessel functions of order `n ∈ ℕ` are
defined by regularized hypergeometric series `𝐅(b, x) = ₀F₁(; b; x) / Γ(b)`
(`Complex.regularizedHGFun 0 {b}`), with integer powers of `z / 2`:

`j_n(z) = (√π/2) (z/2)ⁿ 𝐅(n + 3/2, −(z/2)²)`,
`y_n(z) = (−1)^{n+1} (√π/2) (z/2)^{−n−1} 𝐅(½ − n, −(z/2)²)`,
`i⁽¹⁾_n(z) = (√π/2) (z/2)ⁿ 𝐅(n + 3/2, (z/2)²)`,
`i⁽²⁾_n(z) = (√π/2) (z/2)^{−n−1} 𝐅(½ − n, (z/2)²)`,

so that `j_n` and `i⁽¹⁾_n` are entire, while `y_n` and `i⁽²⁾_n` are holomorphic off `0` and take
the junk value `0` at `0`. On the slit plane they are Bessel functions of half-odd order
(DLMF 10.47.3, 10.47.4, 10.47.7 and 10.47.8):

`j_n(z) = (π/(2z))^{1/2} J_{n+1/2}(z)`,   `y_n(z) = (π/(2z))^{1/2} Y_{n+1/2}(z)`,
`i⁽¹⁾_n(z) = (π/(2z))^{1/2} I_{n+1/2}(z)`,   `i⁽²⁾_n(z) = (π/(2z))^{1/2} I_{−n−1/2}(z)`,

since `(π/(2z))^{1/2} (z/2)^{1/2} = √π/2` there (`Complex.pi_div_two_mul_cpow_one_half_mul_cpow`),
and `Y_{n+1/2} = (−1)^{n+1} J_{−n−1/2}`, `Y_{−n−1/2} = (−1)ⁿ J_{n+1/2}`
(`Complex.besselY_natCast_add_one_half_eq_besselJ`,
`Complex.besselY_neg_natCast_add_one_half_eq_besselJ`).

All four are of the form `w(z) = c (z/2)^m 𝐅(m + 3/2, A z²)` with `m ∈ ℤ` (`m = n` or
`m = −n − 1`) and `A = ∓1/4`. The derivative `𝐅′(b, ·) = 𝐅(b + 1, ·)` and the contiguous relation
`𝐅(b, x) = b 𝐅(b + 1, x) + x 𝐅(b + 2, x)` give the raising and lowering relations
`w_m′ = (m/z) w_m + 4A w_{m+1}` and `w_{m+1}′ = w_m − ((m + 2)/z) w_{m+1}` for
`w_m(z) = (z/2)^m 𝐅(m + 3/2, A z²)`, and these show that every such `w` satisfies
`z² w′′ + 2z w′ − (m(m + 1) + 4A z²) w = 0` for `z ≠ 0`, and `m(m + 1) = n(n + 1)` in both
cases. This gives the spherical Bessel equation `z² w′′ + 2z w′ + (z² − n(n + 1)) w = 0` for `j_n`
and `y_n` (DLMF 10.47.1), and the modified equation `z² w′′ + 2z w′ − (z² + n(n + 1)) w = 0` for
`i⁽¹⁾_n` and `i⁽²⁾_n` (DLMF 10.47.2), directly from the series and at every point of `ℂ`: at
`z = 0` the equations reduce to `n(n + 1) w(0) = 0`, which holds for the values at `0` above.

The relations at `−z` and `iz` (DLMF §10.47(iv) and §10.47(v)) are read off the series: the
arguments of `𝐅` only involve `(z/2)²`, and the power prefactors `(z/2)ⁿ`, `(z/2)^{−n−1}` pick up
`cⁿ`, `c^{−n−1}` under `z ↦ c z`. The reflection formulas for `i⁽¹⁾_n` and `i⁽²⁾_n` then follow
from those for `j_n` and `y_n` through the relations at `iz`.

## Main definitions

* `Complex.sphericalBesselJ`, `Complex.sphericalBesselY`: `j_n` and `y_n`;
* `Complex.modifiedSphericalBesselI1`, `Complex.modifiedSphericalBesselI2`: `i⁽¹⁾_n` and `i⁽²⁾_n`.

## Main results

* `Complex.sphericalBesselJ_zero_eq_sin_div`, `Complex.sphericalBesselY_zero_eq_neg_cos_div`:
  `j₀(z) = sin z / z` and `y₀(z) = −cos z / z` (DLMF 10.49.3, 10.49.5);
* `Complex.modifiedSphericalBesselI1_zero_eq_sinh_div`,
  `Complex.modifiedSphericalBesselI2_zero_eq_cosh_div`: `i⁽¹⁾₀(z) = sinh z / z` and
  `i⁽²⁾₀(z) = cosh z / z` (DLMF 10.49.9, 10.49.11);
* `Complex.sphericalBesselY_apply_zero`, `Complex.modifiedSphericalBesselI2_apply_zero`: the
  totalized values at `z = 0`;
* `Complex.sphericalBesselJ_eq_besselJ`, `Complex.sphericalBesselJ_eq_besselY`: DLMF 10.47.3;
* `Complex.sphericalBesselY_eq_besselY`, `Complex.sphericalBesselY_eq_besselJ`: DLMF 10.47.4;
* `Complex.modifiedSphericalBesselI1_eq_besselI`, `Complex.modifiedSphericalBesselI2_eq_besselI`:
  DLMF 10.47.7 and 10.47.8;
* `Complex.hasDerivAt_half_zpow_mul_regularizedHGFun`,
  `Complex.hasDerivAt_half_zpow_add_one_mul_regularizedHGFun`: the raising and lowering relations
  for the common form `(z/2)^m 𝐅(m + 3/2, A z²)`;
* `Complex.sphericalBesselJ_ode`, `Complex.sphericalBesselY_ode`: DLMF 10.47.1;
* `Complex.modifiedSphericalBesselI1_ode`, `Complex.modifiedSphericalBesselI2_ode`: DLMF 10.47.2;
* `Complex.sphericalBesselJ_add_sphericalBesselY_ode`,
  `Complex.modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_ode`: arbitrary linear
  combinations solve the respective equations, including at zero;
* `Complex.sphericalBesselJ_I_mul`, `Complex.sphericalBesselY_I_mul`: interrelations at `iz`;
* `Complex.sphericalBesselJ_neg`, `Complex.sphericalBesselY_neg`,
  `Complex.modifiedSphericalBesselI1_neg`, `Complex.modifiedSphericalBesselI2_neg`: reflection;
* `Complex.analyticAt_mul_zpow_mul_regularizedHGFun`: analyticity of the common form
  `c (z/2)^m 𝐅(b, A (z/2)²)`;
* `Complex.analyticAt_sphericalBesselJ`, `Complex.analyticAt_modifiedSphericalBesselI1`:
  entire functions; `Complex.analyticAt_sphericalBesselY`,
  `Complex.analyticAt_modifiedSphericalBesselI2`: analyticity off zero.

## References

* *NIST Digital Library of Mathematical Functions*, 10.47, <https://dlmf.nist.gov/10.47>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (6.64) and §10.3.2.
-/

public section

open scoped Real

namespace Complex

/-- The spherical Bessel function of the first kind, normalized by
`j_n(z) = (√π/2) (z/2)^n ₀F₁(; n + 3/2; −(z/2)^2)` with regularized `₀F₁`
(DLMF 10.47.3 and 10.53.1). -/
noncomputable def sphericalBesselJ (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n *
    regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-(z / 2) ^ 2)

/-- The spherical Bessel function of the second kind, normalized by
`y_n(z) = (−1)^(n+1) (√π/2) (z/2)^(−n−1) ₀F₁(; 1/2 − n; −(z/2)^2)` with regularized
`₀F₁` (DLMF 10.47.4). The integer power is totalized at `z = 0`. -/
noncomputable def sphericalBesselY (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ (-((n : ℤ) + 1)) *
    regularizedHGFun 0 {1 / 2 - (n : ℂ)} (-(z / 2) ^ 2)

/-- The modified spherical Bessel function of the first kind, normalized by
`i⁽¹⁾_n(z) = (√π/2) (z/2)^n ₀F₁(; n + 3/2; (z/2)^2)` with regularized `₀F₁`, the entire function
equal on the slit plane to `(π/(2z))^{1/2} I_{n+1/2}(z)` (DLMF 10.47.7). -/
noncomputable def modifiedSphericalBesselI1 (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 3 / 2} ((z / 2) ^ 2)

/-- The modified spherical Bessel function of the second kind, normalized by
`i⁽²⁾_n(z) = (√π/2) (z/2)^(−n−1) ₀F₁(; 1/2 − n; (z/2)^2)` with regularized `₀F₁`, equal on the
slit plane to `(π/(2z))^{1/2} I_{−n−1/2}(z)` (DLMF 10.47.8). The integer power is totalized at
`z = 0`. -/
noncomputable def modifiedSphericalBesselI2 (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ (-((n : ℤ) + 1)) *
    regularizedHGFun 0 {1 / 2 - (n : ℂ)} ((z / 2) ^ 2)

/-- The regularized `₀F₁` expression for `sphericalBesselJ n z`. -/
theorem sphericalBesselJ_def (n : ℕ) (z : ℂ) :
    sphericalBesselJ n z = (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n *
      regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-(z / 2) ^ 2) := by rfl

/-- The regularized `₀F₁` expression for `sphericalBesselY n z`. -/
theorem sphericalBesselY_def (n : ℕ) (z : ℂ) :
    sphericalBesselY n z =
      (-1 : ℂ) ^ (n + 1) * (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ (-((n : ℤ) + 1)) *
        regularizedHGFun 0 {1 / 2 - (n : ℂ)} (-(z / 2) ^ 2) := by rfl

/-- The regularized `₀F₁` expression for `modifiedSphericalBesselI1 n z`. -/
theorem modifiedSphericalBesselI1_def (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI1 n z = (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n *
      regularizedHGFun 0 {(n : ℂ) + 3 / 2} ((z / 2) ^ 2) := by rfl

/-- The regularized `₀F₁` expression for `modifiedSphericalBesselI2 n z`. -/
theorem modifiedSphericalBesselI2_def (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI2 n z = (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ (-((n : ℤ) + 1)) *
      regularizedHGFun 0 {1 / 2 - (n : ℂ)} ((z / 2) ^ 2) := by rfl

/-- At `z = 0`, where the integer power in its definition is totalized, `y_n` takes the value
`0`. -/
@[simp] theorem sphericalBesselY_apply_zero (n : ℕ) : sphericalBesselY n 0 = 0 := by
  rw [sphericalBesselY_def, zero_div, zero_zpow _ (by omega), mul_zero, zero_mul]

/-- At `z = 0`, where the integer power in its definition is totalized, `i⁽²⁾_n` takes the value
`0`. -/
@[simp] theorem modifiedSphericalBesselI2_apply_zero (n : ℕ) :
    modifiedSphericalBesselI2 n 0 = 0 := by
  rw [modifiedSphericalBesselI2_def, zero_div, zero_zpow _ (by omega), mul_zero, zero_mul]

/-- `j_n(iz) = iⁿ i⁽¹⁾_n(z)`, that is `i⁽¹⁾_n(z) = i^{−n} j_n(iz)` (DLMF §10.47(iv)). -/
theorem sphericalBesselJ_I_mul (n : ℕ) (z : ℂ) :
    sphericalBesselJ n (I * z) = I ^ n * modifiedSphericalBesselI1 n z := by
  rw [sphericalBesselJ_def, modifiedSphericalBesselI1_def, mul_div_assoc]
  simp only [mul_pow, I_sq, neg_one_mul, neg_neg]
  ring

/-- `y_n(iz) = i^{n+1} i⁽²⁾_n(z)` (DLMF §10.47(iv)); at `z = 0` both sides are `0`. -/
theorem sphericalBesselY_I_mul (n : ℕ) (z : ℂ) :
    sphericalBesselY n (I * z) = I ^ (n + 1) * modifiedSphericalBesselI2 n z := by
  have hI : I ^ (-((n : ℤ) + 1)) = (-1) ^ (n + 1) * I ^ (n + 1) := by
    rw [← Int.negSucc_eq, zpow_negSucc, ← inv_pow, inv_I, neg_pow]
  have hs := TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) (n + 1)
  simp only [sphericalBesselY_def, modifiedSphericalBesselI2_def, mul_div_assoc,
    mul_zpow, hI, mul_pow, I_sq, neg_one_mul, neg_neg]
  -- the two signs `(−1)^{n+1}` cancel; the rest is the common factor `√π/2 P F` with
  -- `P = (z/2)^{−n−1}` and `F = 𝐅(½ − n, (z/2)²)`
  generalize (z / 2) ^ (-((n : ℤ) + 1)) = P
  generalize regularizedHGFun 0 {1 / 2 - (n : ℂ)} ((z / 2) ^ 2) = F
  linear_combination (I ^ (n + 1) * ((Real.sqrt Real.pi : ℂ) / 2) * P * F) * hs

/-- `j_n(−z) = (−1)ⁿ j_n(z)` (DLMF §10.47(v)). -/
@[simp] theorem sphericalBesselJ_neg (n : ℕ) (z : ℂ) :
    sphericalBesselJ n (-z) = (-1) ^ n * sphericalBesselJ n z := by
  rw [sphericalBesselJ_def, sphericalBesselJ_def, neg_div, neg_sq, neg_pow]
  ring

/-- `y_n(−z) = (−1)^{n+1} y_n(z)` (DLMF §10.47(v)). -/
@[simp] theorem sphericalBesselY_neg (n : ℕ) (z : ℂ) :
    sphericalBesselY n (-z) = (-1) ^ (n + 1) * sphericalBesselY n z := by
  simp only [sphericalBesselY_def, neg_div, neg_sq]
  rw [← Int.negSucc_eq]
  simp only [zpow_negSucc, neg_pow (z / 2), mul_inv, ← inv_pow, inv_neg_one]
  ring

/-- `i⁽¹⁾_n(−z) = (−1)ⁿ i⁽¹⁾_n(z)` (DLMF §10.47(v)). -/
@[simp] theorem modifiedSphericalBesselI1_neg (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI1 n (-z) = (-1) ^ n * modifiedSphericalBesselI1 n z := by
  -- from `j_n(−iz) = (−1)ⁿ j_n(iz)` and `j_n(iz) = iⁿ i⁽¹⁾_n(z)`
  have h := sphericalBesselJ_I_mul n (-z)
  rw [mul_neg, sphericalBesselJ_neg, sphericalBesselJ_I_mul] at h
  exact mul_left_cancel₀ (pow_ne_zero n I_ne_zero) (by linear_combination -h)

/-- `i⁽²⁾_n(−z) = (−1)^{n+1} i⁽²⁾_n(z)` (DLMF §10.47(v)). -/
@[simp] theorem modifiedSphericalBesselI2_neg (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI2 n (-z) = (-1) ^ (n + 1) * modifiedSphericalBesselI2 n z := by
  -- from `y_n(−iz) = (−1)^{n+1} y_n(iz)` and `y_n(iz) = i^{n+1} i⁽²⁾_n(z)`
  have h := sphericalBesselY_I_mul n (-z)
  rw [mul_neg, sphericalBesselY_neg, sphericalBesselY_I_mul] at h
  exact mul_left_cancel₀ (pow_ne_zero (n + 1) I_ne_zero) (by linear_combination -h)

/-- The common form `w ↦ c (w/2)^m 𝐅(b, A (w/2)²)` of the four spherical Bessel functions, with
`m ∈ ℤ`, is analytic at every `z ≠ 0`, and everywhere when `0 ≤ m`. -/
theorem analyticAt_mul_zpow_mul_regularizedHGFun (c b A : ℂ) (m : ℤ) {z : ℂ}
    (hz : z ≠ 0 ∨ 0 ≤ m) :
    AnalyticAt ℂ (fun w => c * (w / 2) ^ m * regularizedHGFun 0 {b} (A * (w / 2) ^ 2)) z := by
  have hF := (analyticAt_regularizedHGFun_zero (b := {b}) (A * (z / 2) ^ 2)).comp
    (f := fun w : ℂ => A * (w / 2) ^ 2) (by fun_prop)
  have hw : AnalyticAt ℂ (fun w : ℂ => w / 2) z := by fun_prop
  refine (analyticAt_const.mul ?_).mul hF
  rcases hz with hz | hm
  · exact hw.fun_zpow (div_ne_zero hz two_ne_zero)
  · exact hw.fun_zpow_nonneg hm

/-- `j_n` is entire. -/
theorem analyticAt_sphericalBesselJ (n : ℕ) (z : ℂ) : AnalyticAt ℂ (sphericalBesselJ n) z :=
  (analyticAt_mul_zpow_mul_regularizedHGFun ((Real.sqrt Real.pi : ℂ) / 2) ((n : ℂ) + 3 / 2) (-1)
    n (.inr (Int.natCast_nonneg n))).congr
    (.of_forall fun w => by simp only [sphericalBesselJ_def, zpow_natCast, neg_one_mul])

/-- `y_n` is holomorphic off `0`. -/
theorem analyticAt_sphericalBesselY (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (sphericalBesselY n) z :=
  (analyticAt_mul_zpow_mul_regularizedHGFun ((-1 : ℂ) ^ (n + 1) * (Real.sqrt Real.pi : ℂ) / 2)
    (1 / 2 - (n : ℂ)) (-1) (-((n : ℤ) + 1)) (.inl hz)).congr
    (.of_forall fun w => by simp only [sphericalBesselY_def, neg_one_mul])

/-- `i⁽¹⁾_n` is entire. -/
theorem analyticAt_modifiedSphericalBesselI1 (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (modifiedSphericalBesselI1 n) z :=
  (analyticAt_mul_zpow_mul_regularizedHGFun ((Real.sqrt Real.pi : ℂ) / 2) ((n : ℂ) + 3 / 2) 1
    n (.inr (Int.natCast_nonneg n))).congr
    (.of_forall fun w => by simp only [modifiedSphericalBesselI1_def, zpow_natCast, one_mul])

/-- `i⁽²⁾_n` is holomorphic off `0`. -/
theorem analyticAt_modifiedSphericalBesselI2 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (modifiedSphericalBesselI2 n) z :=
  (analyticAt_mul_zpow_mul_regularizedHGFun ((Real.sqrt Real.pi : ℂ) / 2) (1 / 2 - (n : ℂ)) 1
    (-((n : ℤ) + 1)) (.inl hz)).congr
    (.of_forall fun w => by simp only [modifiedSphericalBesselI2_def, one_mul])

/-- For `z ≠ 0`, the order-zero spherical Bessel function of the first kind is `sin z / z`
(DLMF 10.49.3). -/
@[simp] theorem sphericalBesselJ_zero_eq_sin_div {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ 0 z = sin z / z := by
  have harg : (z * I) ^ 2 / 4 = -(z / 2) ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  have h := Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four (z * I)
  rw [sinh_mul_I, harg, Gamma_one_half_eq_sqrt] at h
  rw [eq_div_iff hz]
  rw [sphericalBesselJ_def, Nat.cast_zero, zero_add]
  exact mul_right_cancel₀ I_ne_zero (by linear_combination h)

/-- The order-zero spherical Bessel function of the second kind is `-cos z / z`
(DLMF 10.49.5), with both sides totalized to zero at `z = 0`. -/
@[simp] theorem sphericalBesselY_zero_eq_neg_cos_div (z : ℂ) :
    sphericalBesselY 0 z = -cos z / z := by
  have harg : (z * I) ^ 2 / 4 = -(z / 2) ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  have h := Gamma_one_half_mul_regularizedHGFun_sq_div_four (z * I)
  rw [cosh_mul_I, harg, Gamma_one_half_eq_sqrt] at h
  simp only [sphericalBesselY_def, zero_add, pow_one, Nat.cast_zero, sub_zero, zpow_neg,
    zpow_one, ← h, div_eq_mul_inv]
  ring

/-- For `z ≠ 0`, the order-zero modified spherical Bessel function of the first kind is
`sinh z / z` (DLMF 10.49.9). -/
@[simp] theorem modifiedSphericalBesselI1_zero_eq_sinh_div {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselI1 0 z = sinh z / z := by
  have h := Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four z
  rw [show z ^ 2 / 4 = (z / 2) ^ 2 by ring, Gamma_one_half_eq_sqrt] at h
  rw [eq_div_iff hz, modifiedSphericalBesselI1_def, Nat.cast_zero, zero_add, ← h]
  ring

/-- The order-zero modified spherical Bessel function of the second kind is `cosh z / z`
(DLMF 10.49.11), with both sides totalized to zero at `z = 0`. -/
@[simp] theorem modifiedSphericalBesselI2_zero_eq_cosh_div (z : ℂ) :
    modifiedSphericalBesselI2 0 z = cosh z / z := by
  have h := Gamma_one_half_mul_regularizedHGFun_sq_div_four z
  rw [show z ^ 2 / 4 = (z / 2) ^ 2 by ring, Gamma_one_half_eq_sqrt] at h
  simp only [modifiedSphericalBesselI2_def, zero_add, Nat.cast_zero, sub_zero, zpow_neg,
    zpow_one, ← h, div_eq_mul_inv]
  ring

/-! ### Relations to the Bessel functions of half-odd order -/

/-- On the slit plane, the spherical Bessel function of the first kind is the Bessel function of
order `n + 1/2`: `j_n(z) = (π/(2z))^{1/2} J_{n+1/2}(z)` (DLMF 10.47.3). -/
theorem sphericalBesselJ_eq_besselJ (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselJ n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z := by
  rw [besselJ_def, ← mul_assoc, pi_div_two_mul_cpow_one_half_mul_cpow hz, cpow_natCast,
    sphericalBesselJ_def, add_assoc, show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num]

/-- On the slit plane, `j_n(z) = (−1)ⁿ (π/(2z))^{1/2} Y_{−n−1/2}(z)` (DLMF 10.47.3). -/
theorem sphericalBesselJ_eq_besselY (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselJ n z =
      (-1) ^ n * (π / (2 * z)) ^ (1 / 2 : ℂ) * besselY (-((n : ℂ) + 1 / 2)) z := by
  rw [besselY_neg_natCast_add_one_half_eq_besselJ, sphericalBesselJ_eq_besselJ n hz]
  linear_combination -((π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z) *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n

/-- The order `−n − 1/2` is `m + 1/2` for the integer `m = −n − 1`, and then the `₀F₁` parameter
`m + 1/2 + 1` of `J_{m+1/2}` and `I_{m+1/2}` is `1/2 − n`. -/
private theorem intCast_neg_add_one_add_one_half (n : ℕ) :
    (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2 = -((n : ℂ) + 1 / 2)) ∧
      (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2 + 1 = 1 / 2 - n) := by
  constructor <;> push_cast <;> ring

/-- On the slit plane, `y_n(z) = (−1)^{n+1} (π/(2z))^{1/2} J_{−n−1/2}(z)` (DLMF 10.47.4). -/
theorem sphericalBesselY_eq_besselJ (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselY n z =
      (-1) ^ (n + 1) * (π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ (-((n : ℂ) + 1 / 2)) z := by
  obtain ⟨hμ, hb⟩ := intCast_neg_add_one_add_one_half n
  rw [besselJ_def, mul_assoc, ← mul_assoc ((π / (2 * z)) ^ (1 / 2 : ℂ)), ← hμ,
    pi_div_two_mul_cpow_one_half_mul_cpow hz, cpow_intCast, sphericalBesselY_def, hb]
  ring

/-- On the slit plane, the spherical Bessel function of the second kind is the Bessel function of
order `n + 1/2`: `y_n(z) = (π/(2z))^{1/2} Y_{n+1/2}(z)` (DLMF 10.47.4). -/
theorem sphericalBesselY_eq_besselY (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselY n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * besselY ((n : ℂ) + 1 / 2) z := by
  rw [besselY_natCast_add_one_half_eq_besselJ, sphericalBesselY_eq_besselJ n hz]
  ring

/-- On the slit plane, `i⁽¹⁾_n(z) = (π/(2z))^{1/2} I_{n+1/2}(z)` (DLMF 10.47.7). -/
theorem modifiedSphericalBesselI1_eq_besselI (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    modifiedSphericalBesselI1 n z =
      (π / (2 * z)) ^ (1 / 2 : ℂ) * besselI ((n : ℂ) + 1 / 2) z := by
  rw [besselI_def, ← mul_assoc, pi_div_two_mul_cpow_one_half_mul_cpow hz, cpow_natCast,
    modifiedSphericalBesselI1_def, add_assoc, show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num]

/-- On the slit plane, `i⁽²⁾_n(z) = (π/(2z))^{1/2} I_{−n−1/2}(z)` (DLMF 10.47.8). -/
theorem modifiedSphericalBesselI2_eq_besselI (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    modifiedSphericalBesselI2 n z =
      (π / (2 * z)) ^ (1 / 2 : ℂ) * besselI (-((n : ℂ) + 1 / 2)) z := by
  obtain ⟨hμ, hb⟩ := intCast_neg_add_one_add_one_half n
  rw [besselI_def, ← mul_assoc, ← hμ, pi_div_two_mul_cpow_one_half_mul_cpow hz, cpow_intCast,
    modifiedSphericalBesselI2_def, hb]

/-! ### The spherical Bessel equations -/

/-- The raising relation for the common form `w_m(z) = (z/2)^m 𝐅(m + 3/2, A z²)`, `m ∈ ℤ`, of the
spherical Bessel functions: `w_m′ = (m/z) w_m + 4A w_{m+1}` at every `z ≠ 0`. -/
theorem hasDerivAt_half_zpow_mul_regularizedHGFun (A : ℂ) (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w => (w / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 3 / 2} (A * w ^ 2))
      (m / z * ((z / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 3 / 2} (A * z ^ 2)) +
        4 * A * ((z / 2) ^ (m + 1) *
          regularizedHGFun 0 {((m + 1 : ℤ) : ℂ) + 3 / 2} (A * z ^ 2))) z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hP := (hasDerivAt_zpow m (z / 2) (Or.inl hz2)).comp z ((hasDerivAt_id z).div_const 2)
  refine (hP.mul (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq _ A z)).congr_deriv ?_
  rw [show ((m + 1 : ℤ) : ℂ) + 3 / 2 = m + 3 / 2 + 1 by push_cast; ring, zpow_add_one₀ hz2,
    zpow_sub_one₀ hz2]
  simp only [Function.comp_apply, id]
  field_simp
  ring

/-- The lowering relation for the common form `w_m(z) = (z/2)^m 𝐅(m + 3/2, A z²)`, `m ∈ ℤ`, of the
spherical Bessel functions: `w_{m+1}′ = w_m − ((m + 2)/z) w_{m+1}` at every `z ≠ 0`. -/
theorem hasDerivAt_half_zpow_add_one_mul_regularizedHGFun (A : ℂ) (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt
      (fun w => (w / 2) ^ (m + 1) * regularizedHGFun 0 {((m + 1 : ℤ) : ℂ) + 3 / 2} (A * w ^ 2))
      ((z / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 3 / 2} (A * z ^ 2) -
        (m + 2) / z * ((z / 2) ^ (m + 1) *
          regularizedHGFun 0 {((m + 1 : ℤ) : ℂ) + 3 / 2} (A * z ^ 2))) z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  refine (hasDerivAt_half_zpow_mul_regularizedHGFun A (m + 1) hz).congr_deriv ?_
  -- the contiguous relation `𝐅(b, x) = b 𝐅(b + 1, x) + x 𝐅(b + 2, x)`
  rw [regularizedHGFun_zero_singleton_eq_mul_add_mul ((m : ℂ) + 3 / 2),
    show ((m + 1 + 1 : ℤ) : ℂ) + 3 / 2 = m + 3 / 2 + 2 by push_cast; ring,
    show ((m + 1 : ℤ) : ℂ) + 3 / 2 = m + 3 / 2 + 1 by push_cast; ring,
    zpow_add_one₀ hz2 (m + 1), zpow_add_one₀ hz2 m]
  push_cast
  field_simp
  ring

/-- For `m ∈ ℤ`, `w(z) = c (z/2)^m 𝐅(m + 3/2, A z²)` satisfies
`z² w′′ + 2z w′ − (m(m + 1) + 4A z²) w = 0` at every `z ≠ 0`. With `A = ∓1/4` and `m = n` or
`m = −n − 1` this is the spherical Bessel equation (DLMF 10.47.1) and its modified form
(DLMF 10.47.2). -/
private theorem spherical_ode_aux (c A b : ℂ) (m : ℤ) (hb : b = m + 3 / 2) {f : ℂ → ℂ}
    (hf : f = fun w => c * (w / 2) ^ m * regularizedHGFun 0 {b} (A * w ^ 2)) {z : ℂ}
    (hz : z ≠ 0) :
    z ^ 2 * deriv^[2] f z + 2 * z * deriv f z - (m * (m + 1) + 4 * A * z ^ 2) * f z = 0 := by
  subst hb
  -- the first derivative, off `0`, is `(m/w) f + 4A g` with `g` the form of index `m + 1`
  set g : ℂ → ℂ := fun w => c * ((w / 2) ^ (m + 1) *
    regularizedHGFun 0 {((m + 1 : ℤ) : ℂ) + 3 / 2} (A * w ^ 2)) with hg
  have hf' : ∀ w ≠ 0, HasDerivAt f (m / w * f w + 4 * A * g w) w := fun w hw => by
    simp only [hf, hg, mul_assoc c]
    exact ((hasDerivAt_half_zpow_mul_regularizedHGFun A m hw).const_mul c).congr_deriv (by ring)
  have hg' : HasDerivAt g (f z - (m + 2) / z * g z) z := by
    simp only [hf, hg, mul_assoc c]
    exact ((hasDerivAt_half_zpow_add_one_mul_regularizedHGFun A m hz).const_mul c).congr_deriv
      (by ring)
  have hd : deriv f =ᶠ[nhds z] fun w => m / w * f w + 4 * A * g w := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (hf' w hw).deriv
  have hd' := (((hasDerivAt_inv hz).const_mul (m : ℂ)).fun_mul (hf' z hz)).fun_add
    (hg'.const_mul (4 * A))
  simp only [← div_eq_mul_inv] at hd'
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, hd'.deriv, (hf' z hz).deriv]
  field_simp
  ring

/-- The spherical Bessel equation (DLMF 10.47.1) for `j_n`, at every complex `z`:
`z² j_n′′(z) + 2z j_n′(z) + (z² − n(n + 1)) j_n(z) = 0`. -/
theorem sphericalBesselJ_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (sphericalBesselJ n) z + 2 * z * deriv (sphericalBesselJ n) z +
      (z ^ 2 - n * (n + 1)) * sphericalBesselJ n z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n <;> simp [sphericalBesselJ_def]
  have h := spherical_ode_aux ((Real.sqrt Real.pi : ℂ) / 2) (-1 / 4) ((n : ℂ) + 3 / 2) n
    (by push_cast; ring) (f := sphericalBesselJ n) (funext fun w => by
      rw [sphericalBesselJ_def, zpow_natCast, show -(w / 2) ^ 2 = -1 / 4 * w ^ 2 by ring]) hz
  push_cast at h
  linear_combination h

/-- The spherical Bessel equation (DLMF 10.47.1) for `y_n`:
`z² y_n′′(z) + 2z y_n′(z) + (z² − n(n + 1)) y_n(z) = 0` for `z ≠ 0`, and also at `z = 0`, where
`y_n` takes the junk value `0`. -/
theorem sphericalBesselY_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (sphericalBesselY n) z + 2 * z * deriv (sphericalBesselY n) z +
      (z ^ 2 - n * (n + 1)) * sphericalBesselY n z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := spherical_ode_aux ((-1 : ℂ) ^ (n + 1) * (Real.sqrt Real.pi : ℂ) / 2) (-1 / 4)
    (1 / 2 - (n : ℂ)) (-((n : ℤ) + 1)) (by push_cast; ring) (f := sphericalBesselY n)
    (funext fun w => by rw [sphericalBesselY_def, show -(w / 2) ^ 2 = -1 / 4 * w ^ 2 by ring]) hz
  push_cast at h
  linear_combination h

/-- The modified spherical Bessel equation (DLMF 10.47.2) for `i⁽¹⁾_n`, at every complex `z`:
`z² w′′(z) + 2z w′(z) − (z² + n(n + 1)) w(z) = 0`. -/
theorem modifiedSphericalBesselI1_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (modifiedSphericalBesselI1 n) z +
      2 * z * deriv (modifiedSphericalBesselI1 n) z -
        (z ^ 2 + n * (n + 1)) * modifiedSphericalBesselI1 n z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n <;> simp [modifiedSphericalBesselI1_def]
  have h := spherical_ode_aux ((Real.sqrt Real.pi : ℂ) / 2) (1 / 4) ((n : ℂ) + 3 / 2) n
    (by push_cast; ring) (f := modifiedSphericalBesselI1 n) (funext fun w => by
      rw [modifiedSphericalBesselI1_def, zpow_natCast, show (w / 2) ^ 2 = 1 / 4 * w ^ 2 by ring]) hz
  push_cast at h
  linear_combination h

/-- The modified spherical Bessel equation (DLMF 10.47.2) for `i⁽²⁾_n`:
`z² w′′(z) + 2z w′(z) − (z² + n(n + 1)) w(z) = 0` for `z ≠ 0`, and also at `z = 0`, where
`i⁽²⁾_n` takes the junk value `0`. -/
theorem modifiedSphericalBesselI2_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (modifiedSphericalBesselI2 n) z +
      2 * z * deriv (modifiedSphericalBesselI2 n) z -
        (z ^ 2 + n * (n + 1)) * modifiedSphericalBesselI2 n z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := spherical_ode_aux ((Real.sqrt Real.pi : ℂ) / 2) (1 / 4) (1 / 2 - (n : ℂ))
    (-((n : ℤ) + 1)) (by push_cast; ring) (f := modifiedSphericalBesselI2 n) (funext fun w => by
      rw [modifiedSphericalBesselI2_def, show (w / 2) ^ 2 = 1 / 4 * w ^ 2 by ring]) hz
  push_cast at h
  linear_combination h

/-- Every linear combination of `j_n` and `y_n` satisfies the spherical Bessel equation
(DLMF 10.47.1), including at the totalized value at zero. -/
theorem sphericalBesselJ_add_sphericalBesselY_ode (n : ℕ) (a b z : ℂ) :
    z ^ 2 * deriv^[2] (fun w => a * sphericalBesselJ n w + b * sphericalBesselY n w) z +
      2 * z * deriv (fun w => a * sphericalBesselJ n w + b * sphericalBesselY n w) z +
      (z ^ 2 - n * (n + 1)) * (a * sphericalBesselJ n z + b * sphericalBesselY n z) = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n
    · simp
    · simp [sphericalBesselJ_def]
  exact TauCeti.deriv_deriv_linearCombination_eq_zero
    (analyticAt_sphericalBesselJ n z).contDiffAt (analyticAt_sphericalBesselY n hz).contDiffAt
    (sphericalBesselJ_ode n z) (sphericalBesselY_ode n z) a b

/-- Every linear combination of `i⁽¹⁾_n` and `i⁽²⁾_n` satisfies the modified spherical
Bessel equation (DLMF 10.47.2), including at the totalized value at zero. -/
theorem modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_ode (n : ℕ) (a b z : ℂ) :
    z ^ 2 * deriv^[2]
        (fun w => a * modifiedSphericalBesselI1 n w + b * modifiedSphericalBesselI2 n w) z +
      2 * z * deriv
        (fun w => a * modifiedSphericalBesselI1 n w + b * modifiedSphericalBesselI2 n w) z -
      (z ^ 2 + n * (n + 1)) *
        (a * modifiedSphericalBesselI1 n z + b * modifiedSphericalBesselI2 n z) = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n
    · simp
    · simp [modifiedSphericalBesselI1_def]
  have h := TauCeti.deriv_deriv_linearCombination_eq_zero (A := z ^ 2) (B := 2 * z)
    (C := -(z ^ 2 + n * (n + 1)))
    (analyticAt_modifiedSphericalBesselI1 n z).contDiffAt
    (analyticAt_modifiedSphericalBesselI2 n hz).contDiffAt
    (by linear_combination modifiedSphericalBesselI1_ode n z)
    (by linear_combination modifiedSphericalBesselI2_ode n z) a b
  linear_combination h

end Complex
