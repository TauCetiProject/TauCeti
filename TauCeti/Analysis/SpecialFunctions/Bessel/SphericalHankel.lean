/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical
public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Spherical Hankel functions and the modified spherical Bessel function `k_n`

For `n ∈ ℕ` the spherical Bessel functions of the third kind and the modified spherical Bessel
function of the third kind are

`h⁽¹⁾_n = j_n + i y_n`,   `h⁽²⁾_n = j_n − i y_n`,   `k_n = (−1)^{n+1} (π/2) (i⁽¹⁾_n − i⁽²⁾_n)`,

built from the four series-defined functions `j_n`, `y_n`, `i⁽¹⁾_n`, `i⁽²⁾_n`. They are
holomorphic off `0` and take junk values at `0`. On the slit plane they are Bessel functions of
half-odd order (DLMF 10.47.5, 10.47.6 and 10.47.9):

`h⁽¹⁾_n(z) = (π/(2z))^{1/2} H⁽¹⁾_{n+1/2}(z)`,   `h⁽²⁾_n(z) = (π/(2z))^{1/2} H⁽²⁾_{n+1/2}(z)`,
`k_n(z) = (π/(2z))^{1/2} K_{n+1/2}(z)`;

the last one because `sin((n + 1/2)π) = (−1)ⁿ`, so that `K_{n+1/2}` is
`(−1)ⁿ (π/2) (I_{−n−1/2} − I_{n+1/2})`.

The relations between the seven functions at `±z` and `iz` (DLMF §10.47(ii) and §10.47(iii)) are
read off the series: the arguments of `𝐅` only involve `(z/2)²`, and the power prefactors
`(z/2)ⁿ`, `(z/2)^{−n−1}` pick up `cⁿ`, `c^{−n−1}` under `z ↦ c z`. The spherical Bessel equation
for `h⁽¹⁾_n`, `h⁽²⁾_n` (DLMF 10.47.1) and the modified equation for `k_n` (DLMF 10.47.2) follow
from the equations for `j_n`, `y_n`, `i⁽¹⁾_n`, `i⁽²⁾_n` by linearity, at every point of `ℂ`: at
`z = 0` they reduce to `n(n + 1) w(0) = 0`.

## Main definitions

* `Complex.sphericalHankelH1`, `Complex.sphericalHankelH2`: `h⁽¹⁾_n` and `h⁽²⁾_n`;
* `Complex.modifiedSphericalBesselK`: `k_n`.

## Main results

* `Complex.sphericalHankelH1_eq_hankelH1`, `Complex.sphericalHankelH2_eq_hankelH2`: DLMF 10.47.5
  and 10.47.6;
* `Complex.modifiedSphericalBesselK_eq_besselK`: DLMF 10.47.9;
* `Complex.sphericalHankelH1_zero_eq`, `Complex.sphericalHankelH2_zero_eq`,
  `Complex.modifiedSphericalBesselK_zero_eq`: `h⁽¹⁾₀(z) = −i e^{iz}/z`, `h⁽²⁾₀(z) = i e^{−iz}/z`
  and `k₀(z) = (π/2) e^{−z}/z` (DLMF 10.49.7 and 10.49.13, and 10.49.7 conjugated for `h⁽²⁾₀`);
* `Complex.sphericalBesselJ_I_mul`, `Complex.sphericalBesselY_I_mul`,
  `Complex.modifiedSphericalBesselK_eq_sphericalHankelH1`,
  `Complex.modifiedSphericalBesselK_eq_sphericalHankelH2`: the interrelations at `iz`;
* `Complex.sphericalBesselJ_neg`, `Complex.sphericalBesselY_neg`, `Complex.sphericalHankelH1_neg`,
  `Complex.sphericalHankelH2_neg`, `Complex.modifiedSphericalBesselI1_neg`,
  `Complex.modifiedSphericalBesselI2_neg`, `Complex.modifiedSphericalBesselK_neg`: the
  reflection formulas;
* `Complex.sphericalHankelH1_ode`, `Complex.sphericalHankelH2_ode`: DLMF 10.47.1;
* `Complex.modifiedSphericalBesselK_ode`: DLMF 10.47.2.

## References

* *NIST Digital Library of Mathematical Functions*, 10.47, <https://dlmf.nist.gov/10.47>,
  and 10.49, <https://dlmf.nist.gov/10.49>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (6.64) and §10.3.2.
-/

public section

open scoped Real

namespace Complex

/-- The spherical Bessel function of the third kind `h⁽¹⁾_n = j_n + i y_n` (DLMF 10.47.10). -/
noncomputable def sphericalHankelH1 (n : ℕ) (z : ℂ) : ℂ :=
  sphericalBesselJ n z + I * sphericalBesselY n z

/-- The spherical Bessel function of the third kind `h⁽²⁾_n = j_n − i y_n` (DLMF 10.47.11). -/
noncomputable def sphericalHankelH2 (n : ℕ) (z : ℂ) : ℂ :=
  sphericalBesselJ n z - I * sphericalBesselY n z

/-- The modified spherical Bessel function of the third kind
`k_n = (−1)^{n+1} (π/2) (i⁽¹⁾_n − i⁽²⁾_n)`, equal on the slit plane to
`(π/(2z))^{1/2} K_{n+1/2}(z)` (DLMF 10.47.9). -/
noncomputable def modifiedSphericalBesselK (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * ((π : ℂ) / 2) *
    (modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z)

/-- The defining expression for `sphericalHankelH1 n z`. -/
theorem sphericalHankelH1_def (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n z = sphericalBesselJ n z + I * sphericalBesselY n z := by rfl

/-- The defining expression for `sphericalHankelH2 n z`. -/
theorem sphericalHankelH2_def (n : ℕ) (z : ℂ) :
    sphericalHankelH2 n z = sphericalBesselJ n z - I * sphericalBesselY n z := by rfl

/-- The defining expression for `modifiedSphericalBesselK n z`. -/
theorem modifiedSphericalBesselK_def (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n z = (-1 : ℂ) ^ (n + 1) * ((π : ℂ) / 2) *
      (modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z) := by rfl

/-- `h⁽¹⁾_n + h⁽²⁾_n = 2 j_n`. -/
theorem sphericalHankelH1_add_sphericalHankelH2 (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n z + sphericalHankelH2 n z = 2 * sphericalBesselJ n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def]
  ring

/-- `h⁽¹⁾_n − h⁽²⁾_n = 2i y_n`. -/
theorem sphericalHankelH1_sub_sphericalHankelH2 (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n z - sphericalHankelH2 n z = 2 * I * sphericalBesselY n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def]
  ring

/-! ### Relations to the Bessel functions of half-odd order -/

/-- On the slit plane, `h⁽¹⁾_n(z) = (π/(2z))^{1/2} H⁽¹⁾_{n+1/2}(z)` (DLMF 10.47.5). -/
theorem sphericalHankelH1_eq_hankelH1 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalHankelH1 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH1 ((n : ℂ) + 1 / 2) z := by
  rw [sphericalHankelH1_def, sphericalBesselJ_eq_besselJ n hz, sphericalBesselY_eq_besselY n hz,
    hankelH1_def]
  ring

/-- On the slit plane, `h⁽²⁾_n(z) = (π/(2z))^{1/2} H⁽²⁾_{n+1/2}(z)` (DLMF 10.47.6). -/
theorem sphericalHankelH2_eq_hankelH2 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalHankelH2 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH2 ((n : ℂ) + 1 / 2) z := by
  rw [sphericalHankelH2_def, sphericalBesselJ_eq_besselJ n hz, sphericalBesselY_eq_besselY n hz,
    hankelH2_def]
  ring

/-- On the slit plane, `k_n(z) = (π/(2z))^{1/2} K_{n+1/2}(z)` (DLMF 10.47.9). -/
theorem modifiedSphericalBesselK_eq_besselK (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    modifiedSphericalBesselK n z =
      (π / (2 * z)) ^ (1 / 2 : ℂ) * besselK ((n : ℂ) + 1 / 2) z := by
  have hsin : sin (((n : ℂ) + 1 / 2) * π) = (-1) ^ n := by
    simpa using sin_intCast_add_one_half_mul_pi n
  have hν : ∀ k : ℤ, (n : ℂ) + 1 / 2 ≠ k := fun k hk => by
    have h := sin_int_mul_pi k
    rw [← hk, hsin] at h
    exact pow_ne_zero n (neg_ne_zero.2 one_ne_zero) h
  have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_pow, inv_neg, inv_one]
  rw [besselK_eq_div_sin hν, hsin, div_eq_mul_inv _ ((-1 : ℂ) ^ n), hinv,
    modifiedSphericalBesselK_def, modifiedSphericalBesselI1_eq_besselI n hz,
    modifiedSphericalBesselI2_eq_besselI n hz]
  ring

/-! ### Order zero -/

/-- For `z ≠ 0`, `h⁽¹⁾₀(z) = −i e^{iz}/z` (DLMF 10.49.7). -/
theorem sphericalHankelH1_zero_eq {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH1 0 z = -I * cexp (I * z) / z := by
  rw [sphericalHankelH1_def, sphericalBesselJ_zero_eq_sin_div hz,
    sphericalBesselY_zero_eq_neg_cos_div, mul_comm I z, exp_mul_I]
  field_simp
  linear_combination sin z * I_sq

/-- For `z ≠ 0`, `h⁽²⁾₀(z) = i e^{−iz}/z` (DLMF 10.49.7, conjugated). -/
theorem sphericalHankelH2_zero_eq {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH2 0 z = I * cexp (-(I * z)) / z := by
  rw [sphericalHankelH2_def, sphericalBesselJ_zero_eq_sin_div hz,
    sphericalBesselY_zero_eq_neg_cos_div, mul_comm I z, ← neg_mul, exp_mul_I, cos_neg, sin_neg]
  field_simp
  linear_combination sin z * I_sq

/-- For `z ≠ 0`, `k₀(z) = (π/2) e^{−z}/z` (DLMF 10.49.13). -/
theorem modifiedSphericalBesselK_zero_eq {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselK 0 z = π / 2 * cexp (-z) / z := by
  rw [modifiedSphericalBesselK_def, modifiedSphericalBesselI1_zero_eq_sinh_div hz,
    modifiedSphericalBesselI2_zero_eq_cosh_div, ← cosh_sub_sinh]
  ring

/-! ### Interrelations at `iz` -/

/-- The power `w^{−n−1}` as the inverse of a natural power. -/
private theorem zpow_neg_natCast_add_one (w : ℂ) (n : ℕ) :
    w ^ (-((n : ℤ) + 1)) = (w ^ (n + 1))⁻¹ := by
  rw [zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-- `j_n(iz) = iⁿ i⁽¹⁾_n(z)`, that is `i⁽¹⁾_n(z) = i^{−n} j_n(iz)` (DLMF §10.47(ii)). -/
theorem sphericalBesselJ_I_mul (n : ℕ) (z : ℂ) :
    sphericalBesselJ n (I * z) = I ^ n * modifiedSphericalBesselI1 n z := by
  rw [sphericalBesselJ_def, modifiedSphericalBesselI1_def, mul_div_assoc]
  simp only [mul_pow, I_sq, neg_one_mul, neg_neg]
  ring

/-- `y_n(iz) = i^{n+1} i⁽²⁾_n(z)` (DLMF §10.47(ii)); at `z = 0` both sides are `0`. -/
theorem sphericalBesselY_I_mul (n : ℕ) (z : ℂ) :
    sphericalBesselY n (I * z) = I ^ (n + 1) * modifiedSphericalBesselI2 n z := by
  have h : (-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [sphericalBesselY_def, modifiedSphericalBesselI2_def, mul_div_assoc I z 2,
    zpow_neg_natCast_add_one, zpow_neg_natCast_add_one, mul_pow I (z / 2) (n + 1), mul_inv,
    ← inv_pow, inv_I, neg_pow I, mul_pow I (z / 2) 2, I_sq, neg_one_mul, neg_neg]
  linear_combination (I ^ (n + 1) * ((Real.sqrt Real.pi : ℂ) / 2) * ((z / 2) ^ (n + 1))⁻¹ *
    regularizedHGFun 0 {1 / 2 - (n : ℂ)} ((z / 2) ^ 2)) * h

/-- `k_n(z) = −(π/2) iⁿ h⁽¹⁾_n(iz)` (DLMF §10.47(ii)). -/
theorem modifiedSphericalBesselK_eq_sphericalHankelH1 (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n z = -(π / 2) * I ^ n * sphericalHankelH1 n (I * z) := by
  rw [sphericalHankelH1_def, sphericalBesselJ_I_mul, sphericalBesselY_I_mul,
    modifiedSphericalBesselK_def]
  have h : I ^ n * I ^ n = (-1) ^ n := by rw [← mul_pow, I_mul_I]
  linear_combination (π / 2 * (modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z))
    * h + (π / 2 * modifiedSphericalBesselI2 n z * I ^ n * I ^ n) * I_sq

/-! ### Reflection formulas -/

/-- `j_n(−z) = (−1)ⁿ j_n(z)` (DLMF §10.47(iii)). -/
theorem sphericalBesselJ_neg (n : ℕ) (z : ℂ) :
    sphericalBesselJ n (-z) = (-1) ^ n * sphericalBesselJ n z := by
  rw [sphericalBesselJ_def, sphericalBesselJ_def, neg_div, neg_sq, neg_pow]
  ring

/-- `y_n(−z) = (−1)^{n+1} y_n(z)` (DLMF §10.47(iii)). -/
theorem sphericalBesselY_neg (n : ℕ) (z : ℂ) :
    sphericalBesselY n (-z) = (-1) ^ (n + 1) * sphericalBesselY n z := by
  have hinv : ((-1 : ℂ) ^ (n + 1))⁻¹ = (-1) ^ (n + 1) := by rw [← inv_pow, inv_neg, inv_one]
  rw [sphericalBesselY_def, sphericalBesselY_def, neg_div, neg_sq, zpow_neg_natCast_add_one,
    zpow_neg_natCast_add_one, neg_pow (z / 2), mul_inv, hinv]
  ring

/-- `i⁽¹⁾_n(−z) = (−1)ⁿ i⁽¹⁾_n(z)` (DLMF §10.47(iii)). -/
theorem modifiedSphericalBesselI1_neg (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI1 n (-z) = (-1) ^ n * modifiedSphericalBesselI1 n z := by
  rw [modifiedSphericalBesselI1_def, modifiedSphericalBesselI1_def, neg_div, neg_sq, neg_pow]
  ring

/-- `i⁽²⁾_n(−z) = (−1)^{n+1} i⁽²⁾_n(z)` (DLMF §10.47(iii)). -/
theorem modifiedSphericalBesselI2_neg (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI2 n (-z) = (-1) ^ (n + 1) * modifiedSphericalBesselI2 n z := by
  have hinv : ((-1 : ℂ) ^ (n + 1))⁻¹ = (-1) ^ (n + 1) := by rw [← inv_pow, inv_neg, inv_one]
  rw [modifiedSphericalBesselI2_def, modifiedSphericalBesselI2_def, neg_div, neg_sq,
    zpow_neg_natCast_add_one, zpow_neg_natCast_add_one, neg_pow (z / 2), mul_inv, hinv]
  ring

/-- `h⁽¹⁾_n(−z) = (−1)ⁿ h⁽²⁾_n(z)` (DLMF §10.47(iii)). -/
theorem sphericalHankelH1_neg (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n (-z) = (-1) ^ n * sphericalHankelH2 n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def, sphericalBesselJ_neg, sphericalBesselY_neg]
  ring

/-- `h⁽²⁾_n(−z) = (−1)ⁿ h⁽¹⁾_n(z)` (DLMF §10.47(iii)). -/
theorem sphericalHankelH2_neg (n : ℕ) (z : ℂ) :
    sphericalHankelH2 n (-z) = (-1) ^ n * sphericalHankelH1 n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def, sphericalBesselJ_neg, sphericalBesselY_neg]
  ring

/-- `k_n(−z) = −(π/2) (i⁽¹⁾_n(z) + i⁽²⁾_n(z))` (DLMF §10.47(iii)). -/
theorem modifiedSphericalBesselK_neg (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n (-z) =
      -(π / 2) * (modifiedSphericalBesselI1 n z + modifiedSphericalBesselI2 n z) := by
  rw [modifiedSphericalBesselK_def, modifiedSphericalBesselI1_neg, modifiedSphericalBesselI2_neg]
  have h : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(π / 2) * (modifiedSphericalBesselI1 n z +
    modifiedSphericalBesselI2 n z)) * h

/-- `k_n(z) = −(π/2) (−i)ⁿ h⁽²⁾_n(−iz)` (DLMF §10.47(ii)). -/
theorem modifiedSphericalBesselK_eq_sphericalHankelH2 (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n z = -(π / 2) * (-I) ^ n * sphericalHankelH2 n (-(I * z)) := by
  rw [sphericalHankelH2_neg, modifiedSphericalBesselK_eq_sphericalHankelH1, neg_pow I]
  have h : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (π / 2 * I ^ n * sphericalHankelH1 n (I * z)) * h

/-! ### Analyticity -/

/-- `j_n` is entire. -/
theorem analyticAt_sphericalBesselJ (n : ℕ) (z : ℂ) : AnalyticAt ℂ (sphericalBesselJ n) z := by
  rw [funext (sphericalBesselJ_def n)]
  have hF := (analyticAt_regularizedHGFun_zero (b := {(n : ℂ) + 3 / 2}) (-(z / 2) ^ 2)).comp
    (f := fun w : ℂ => -(w / 2) ^ 2) (by fun_prop)
  exact (analyticAt_const.mul ((by fun_prop : AnalyticAt ℂ (fun w : ℂ => w / 2) z).pow n)).mul hF

/-- `y_n` is holomorphic off `0`. -/
theorem analyticAt_sphericalBesselY (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (sphericalBesselY n) z := by
  rw [funext (sphericalBesselY_def n)]
  have hF := (analyticAt_regularizedHGFun_zero (b := {1 / 2 - (n : ℂ)}) (-(z / 2) ^ 2)).comp
    (f := fun w : ℂ => -(w / 2) ^ 2) (by fun_prop)
  exact (analyticAt_const.mul ((by fun_prop : AnalyticAt ℂ (fun w : ℂ => w / 2) z).zpow
    (div_ne_zero hz two_ne_zero))).mul hF

/-- `i⁽¹⁾_n` is entire. -/
theorem analyticAt_modifiedSphericalBesselI1 (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (modifiedSphericalBesselI1 n) z := by
  rw [funext (modifiedSphericalBesselI1_def n)]
  have hF := (analyticAt_regularizedHGFun_zero (b := {(n : ℂ) + 3 / 2}) ((z / 2) ^ 2)).comp
    (f := fun w : ℂ => (w / 2) ^ 2) (by fun_prop)
  exact (analyticAt_const.mul ((by fun_prop : AnalyticAt ℂ (fun w : ℂ => w / 2) z).pow n)).mul hF

/-- `i⁽²⁾_n` is holomorphic off `0`. -/
theorem analyticAt_modifiedSphericalBesselI2 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (modifiedSphericalBesselI2 n) z := by
  rw [funext (modifiedSphericalBesselI2_def n)]
  have hF := (analyticAt_regularizedHGFun_zero (b := {1 / 2 - (n : ℂ)}) ((z / 2) ^ 2)).comp
    (f := fun w : ℂ => (w / 2) ^ 2) (by fun_prop)
  exact (analyticAt_const.mul ((by fun_prop : AnalyticAt ℂ (fun w : ℂ => w / 2) z).zpow
    (div_ne_zero hz two_ne_zero))).mul hF

/-! ### The spherical Bessel equations -/

/-- The spherical Bessel equation (DLMF 10.47.1) for `h⁽¹⁾_n`:
`z² w′′(z) + 2z w′(z) + (z² − n(n + 1)) w(z) = 0` for `z ≠ 0`, and also at `z = 0`, where
`y_n` takes the junk value `0`. -/
theorem sphericalHankelH1_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (sphericalHankelH1 n) z + 2 * z * deriv (sphericalHankelH1 n) z +
      (z ^ 2 - n * (n + 1)) * sphericalHankelH1 n z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n
    · simp
    · rw [sphericalHankelH1_def, sphericalBesselY_def, zero_div, zero_zpow _ (by omega)]
      simp [sphericalBesselJ_def]
  have hJ := (analyticAt_sphericalBesselJ n z).contDiffAt (n := 2)
  have hY := (analyticAt_const.mul (analyticAt_sphericalBesselY n hz)).contDiffAt (n := 2)
    (f := fun w => I * sphericalBesselY n w)
  have key : ∀ k ≤ 2, iteratedDeriv k (sphericalHankelH1 n) z =
      iteratedDeriv k (sphericalBesselJ n) z + I * iteratedDeriv k (sphericalBesselY n) z := by
    intro k hk
    rw [show sphericalHankelH1 n = sphericalBesselJ n + fun w => I * sphericalBesselY n w from rfl,
      iteratedDeriv_add (hJ.of_le (by exact_mod_cast hk)) (hY.of_le (by exact_mod_cast hk)),
      iteratedDeriv_const_mul_field]
  have h1 := key 1 (by norm_num)
  have h2 := key 2 le_rfl
  simp only [iteratedDeriv_eq_iterate, Function.iterate_one] at h1 h2
  rw [h1, h2, sphericalHankelH1_def]
  linear_combination sphericalBesselJ_ode n z + I * sphericalBesselY_ode n z

/-- The spherical Bessel equation (DLMF 10.47.1) for `h⁽²⁾_n`:
`z² w′′(z) + 2z w′(z) + (z² − n(n + 1)) w(z) = 0` for `z ≠ 0`, and also at `z = 0`, where
`y_n` takes the junk value `0`. -/
theorem sphericalHankelH2_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (sphericalHankelH2 n) z + 2 * z * deriv (sphericalHankelH2 n) z +
      (z ^ 2 - n * (n + 1)) * sphericalHankelH2 n z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n
    · simp
    · rw [sphericalHankelH2_def, sphericalBesselY_def, zero_div, zero_zpow _ (by omega)]
      simp [sphericalBesselJ_def]
  have hJ := (analyticAt_sphericalBesselJ n z).contDiffAt (n := 2)
  have hY := (analyticAt_const.mul (analyticAt_sphericalBesselY n hz)).contDiffAt (n := 2)
    (f := fun w => I * sphericalBesselY n w)
  have key : ∀ k ≤ 2, iteratedDeriv k (sphericalHankelH2 n) z =
      iteratedDeriv k (sphericalBesselJ n) z - I * iteratedDeriv k (sphericalBesselY n) z := by
    intro k hk
    rw [show sphericalHankelH2 n = sphericalBesselJ n - fun w => I * sphericalBesselY n w from rfl,
      iteratedDeriv_sub (hJ.of_le (by exact_mod_cast hk)) (hY.of_le (by exact_mod_cast hk)),
      iteratedDeriv_const_mul_field]
  have h1 := key 1 (by norm_num)
  have h2 := key 2 le_rfl
  simp only [iteratedDeriv_eq_iterate, Function.iterate_one] at h1 h2
  rw [h1, h2, sphericalHankelH2_def]
  linear_combination sphericalBesselJ_ode n z - I * sphericalBesselY_ode n z

/-- The modified spherical Bessel equation (DLMF 10.47.2) for `k_n`:
`z² w′′(z) + 2z w′(z) − (z² + n(n + 1)) w(z) = 0` for `z ≠ 0`, and also at `z = 0`, where
`i⁽²⁾_n` takes the junk value `0`. -/
theorem modifiedSphericalBesselK_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (modifiedSphericalBesselK n) z +
      2 * z * deriv (modifiedSphericalBesselK n) z -
        (z ^ 2 + n * (n + 1)) * modifiedSphericalBesselK n z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n
    · simp
    · rw [modifiedSphericalBesselK_def, modifiedSphericalBesselI2_def, zero_div,
        zero_zpow _ (by omega)]
      simp [modifiedSphericalBesselI1_def]
  set c : ℂ := (-1 : ℂ) ^ (n + 1) * ((π : ℂ) / 2)
  have h1 := (analyticAt_modifiedSphericalBesselI1 n z).contDiffAt (n := 2)
  have h2 := (analyticAt_modifiedSphericalBesselI2 n hz).contDiffAt (n := 2)
  have key : ∀ k ≤ 2, iteratedDeriv k (modifiedSphericalBesselK n) z =
      c * (iteratedDeriv k (modifiedSphericalBesselI1 n) z -
        iteratedDeriv k (modifiedSphericalBesselI2 n) z) := by
    intro k hk
    rw [show modifiedSphericalBesselK n = fun w => c *
        (modifiedSphericalBesselI1 n - modifiedSphericalBesselI2 n) w from rfl,
      iteratedDeriv_const_mul_field, iteratedDeriv_sub (h1.of_le (by exact_mod_cast hk))
        (h2.of_le (by exact_mod_cast hk))]
  have k1 := key 1 (by norm_num)
  have k2 := key 2 le_rfl
  simp only [iteratedDeriv_eq_iterate, Function.iterate_one] at k1 k2
  rw [k1, k2, modifiedSphericalBesselK_def]
  linear_combination c * (modifiedSphericalBesselI1_ode n z - modifiedSphericalBesselI2_ode n z)

end Complex
