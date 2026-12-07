/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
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

since `(π/(2z))^{1/2} (z/2)^{1/2} = √π/2` there, and `Y_{n+1/2} = (−1)^{n+1} J_{−n−1/2}`,
`Y_{−n−1/2} = (−1)ⁿ J_{n+1/2}` (`Complex.besselY_natCast_add_one_half_eq_besselJ`,
`Complex.besselY_neg_natCast_add_one_half_eq_besselJ`).

All four are of the form `w(z) = c (z/2)^m 𝐅(m + 3/2, A z²)` with `m ∈ ℤ` (`m = n` or
`m = −n − 1`) and `A = ∓1/4`. The derivative `𝐅′(b, ·) = 𝐅(b + 1, ·)` and the contiguous relation
`𝐅(b, x) = b 𝐅(b + 1, x) + x 𝐅(b + 2, x)` show that every such `w` satisfies
`z² w′′ + 2z w′ − (m(m + 1) + 4A z²) w = 0` for `z ≠ 0`, and `m(m + 1) = n(n + 1)` in both
cases. This gives the spherical Bessel equation `z² w′′ + 2z w′ + (z² − n(n + 1)) w = 0` for `j_n`
and `y_n` (DLMF 10.47.1), and the modified equation `z² w′′ + 2z w′ − (z² + n(n + 1)) w = 0` for
`i⁽¹⁾_n` and `i⁽²⁾_n` (DLMF 10.47.2), directly from the series and at every point of `ℂ`: at
`z = 0` the equations reduce to `n(n + 1) w(0) = 0`, which holds for the values at `0` above.

## Main definitions

* `Complex.sphericalBesselJ`, `Complex.sphericalBesselY`: `j_n` and `y_n`;
* `Complex.modifiedSphericalBesselI1`, `Complex.modifiedSphericalBesselI2`: `i⁽¹⁾_n` and `i⁽²⁾_n`.

## Main results

* `Complex.sphericalBesselJ_zero_eq_sin_div`, `Complex.sphericalBesselY_zero_eq_neg_cos_div`:
  `j₀(z) = sin z / z` and `y₀(z) = −cos z / z` (DLMF 10.49.3, 10.49.5);
* `Complex.modifiedSphericalBesselI1_zero_eq_sinh_div`,
  `Complex.modifiedSphericalBesselI2_zero_eq_cosh_div`: `i⁽¹⁾₀(z) = sinh z / z` and
  `i⁽²⁾₀(z) = cosh z / z` (DLMF 10.49.9, 10.49.11);
* `Complex.sphericalBesselJ_eq_besselJ`, `Complex.sphericalBesselJ_eq_besselY`: DLMF 10.47.3;
* `Complex.sphericalBesselY_eq_besselY`, `Complex.sphericalBesselY_eq_besselJ`: DLMF 10.47.4;
* `Complex.modifiedSphericalBesselI1_eq_besselI`, `Complex.modifiedSphericalBesselI2_eq_besselI`:
  DLMF 10.47.7 and 10.47.8;
* `Complex.sphericalBesselJ_ode`, `Complex.sphericalBesselY_ode`: DLMF 10.47.1;
* `Complex.modifiedSphericalBesselI1_ode`, `Complex.modifiedSphericalBesselI2_ode`: DLMF 10.47.2.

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
equal to `(π/(2z))^{1/2} I_{n+1/2}(z)` (DLMF 10.47.7). -/
noncomputable def modifiedSphericalBesselI1 (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 3 / 2} ((z / 2) ^ 2)

/-- The modified spherical Bessel function of the second kind, normalized by
`i⁽²⁾_n(z) = (√π/2) (z/2)^(−n−1) ₀F₁(; 1/2 − n; (z/2)^2)` with regularized `₀F₁`, equal to
`(π/(2z))^{1/2} I_{−n−1/2}(z)` (DLMF 10.47.8). The integer power is totalized at `z = 0`. -/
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

/-- On the slit plane, `(π/(2z))^{1/2} (z/2)^{μ + 1/2} = (√π/2) (z/2)^μ` with principal powers:
this is how the factor `(π/(2z))^{1/2}` of DLMF 10.47.3–10.47.8 absorbs the half-odd part of the
power in the Bessel series. -/
private theorem pi_div_two_mul_cpow_one_half_mul_cpow {z : ℂ} (hz : z ∈ slitPlane) (μ : ℂ) :
    (π / (2 * z)) ^ (1 / 2 : ℂ) * (z / 2) ^ (μ + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ μ := by
  have hz₀ := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz₀ two_ne_zero
  have harg : (z / 2).arg ≠ π := by simpa only [arg_div_ofNat] using slitPlane_arg_ne_pi hz
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz2)
  -- `π/(2z) = (π/4)/(z/2)` and `(π/4)^{1/2} = √π/2`
  have h := TauCeti.one_div_cpow_mul_ofReal_rpow harg (by positivity : (0 : ℝ) ≤ π / 4) (1 / 2)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]] at h
  have hbase : (π : ℂ) / 4 / (z / 2) = π / (2 * z) := by
    field_simp
    ring
  norm_num only [ofReal_div, ofReal_ofNat, ofReal_one, hbase] at h
  rw [cpow_add _ _ hz2, ← h]
  field_simp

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
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; norm_num
  rw [besselY_neg_natCast_add_one_half_eq_besselJ, sphericalBesselJ_eq_besselJ n hz]
  linear_combination -((π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z) * h1

/-- On the slit plane, `y_n(z) = (−1)^{n+1} (π/(2z))^{1/2} J_{−n−1/2}(z)` (DLMF 10.47.4). -/
theorem sphericalBesselY_eq_besselJ (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselY n z =
      (-1) ^ (n + 1) * (π / (2 * z)) ^ (1 / 2 : ℂ) * besselJ (-((n : ℂ) + 1 / 2)) z := by
  have hμ : -((n : ℂ) + 1 / 2) = ((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2 := by push_cast; ring
  rw [besselJ_def, mul_assoc, ← mul_assoc ((π / (2 * z)) ^ (1 / 2 : ℂ)), hμ,
    pi_div_two_mul_cpow_one_half_mul_cpow hz, cpow_intCast, sphericalBesselY_def,
    show (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2 + 1) = 1 / 2 - n by push_cast; ring]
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
  have hμ : -((n : ℂ) + 1 / 2) = ((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2 := by push_cast; ring
  rw [besselI_def, ← mul_assoc, hμ, pi_div_two_mul_cpow_one_half_mul_cpow hz, cpow_intCast,
    modifiedSphericalBesselI2_def,
    show (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2 + 1) = 1 / 2 - n by push_cast; ring]

/-! ### The spherical Bessel equations -/

/-- For `m ∈ ℤ`, `w(z) = c (z/2)^m 𝐅(m + 3/2, A z²)` satisfies
`z² w′′ + 2z w′ − (m(m + 1) + 4A z²) w = 0` at every `z ≠ 0`. With `A = ∓1/4` and `m = n` or
`m = −n − 1` this is the spherical Bessel equation (DLMF 10.47.1) and its modified form
(DLMF 10.47.2). -/
private theorem spherical_ode_aux (c A b : ℂ) (m : ℤ) (hb : b = m + 3 / 2) {f : ℂ → ℂ}
    (hf : f = fun w => c * (w / 2) ^ m * regularizedHGFun 0 {b} (A * w ^ 2)) {z : ℂ}
    (hz : z ≠ 0) :
    z ^ 2 * deriv^[2] f z + 2 * z * deriv f z - (m * (m + 1) + 4 * A * z ^ 2) * f z = 0 := by
  set F : ℂ → ℂ → ℂ := fun b w => regularizedHGFun 0 {b} (A * w ^ 2) with hF
  have hP : ∀ w ≠ 0, HasDerivAt (fun w : ℂ => (w / 2) ^ m) (m * (w / 2) ^ m / w) w := by
    intro w hw
    have hw2 : w / 2 ≠ 0 := div_ne_zero hw two_ne_zero
    refine ((hasDerivAt_zpow m (w / 2) (Or.inl hw2)).comp w
      ((hasDerivAt_id w).div_const 2)).congr_deriv ?_
    rw [zpow_sub_one₀ hw2]
    field_simp
  -- the first derivative, off `0`
  set D : ℂ → ℂ := fun w => c * (w / 2) ^ m * (m / w * F b w + 2 * A * w * F (b + 1) w)
    with hD
  have hf' : ∀ w ≠ 0, HasDerivAt f (D w) w := by
    intro w hw
    rw [hf]
    exact (((hP w hw).const_mul c).mul
      (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq b A w)).congr_deriv
      (by simp only [hD, hF]; field_simp)
  have hd : deriv f =ᶠ[nhds z] D := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (hf' w hw).deriv
  -- the second derivative at `z`
  have hD' : HasDerivAt D
      (c * (m * (z / 2) ^ m / z) * (m / z * F b z + 2 * A * z * F (b + 1) z) +
        c * (z / 2) ^ m * ((0 * z - m * 1) / z ^ 2 * F b z +
          m / z * (2 * A * z * F (b + 1) z) +
          (2 * A * 1 * F (b + 1) z + 2 * A * z * (2 * A * z * F (b + 1 + 1) z)))) z :=
    ((hP z hz).const_mul c).mul ((((hasDerivAt_const z (m : ℂ)).div (hasDerivAt_id z) hz).mul
      (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq b A z)).add
      (((hasDerivAt_id z).const_mul (2 * A)).mul
        (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (b + 1) A z)))
  -- the contiguous relation `𝐅(b, x) = b 𝐅(b + 1, x) + x 𝐅(b + 2, x)`
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul b (A * z ^ 2)
  rw [show b + 2 = b + 1 + 1 by ring] at hc
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, hD'.deriv, (hf' z hz).deriv,
    hf]
  simp only [hD, hF] at hc ⊢
  rw [hc]
  subst hb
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
  · rw [sphericalBesselY_def, zero_div, zero_zpow _ (by omega)]
    simp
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
  · rw [modifiedSphericalBesselI2_def, zero_div, zero_zpow _ (by omega)]
    simp
  have h := spherical_ode_aux ((Real.sqrt Real.pi : ℂ) / 2) (1 / 4) (1 / 2 - (n : ℂ))
    (-((n : ℤ) + 1)) (by push_cast; ring) (f := modifiedSphericalBesselI2 n) (funext fun w => by
      rw [modifiedSphericalBesselI2_def, show (w / 2) ^ 2 = 1 / 4 * w ^ 2 by ring]) hz
  push_cast at h
  linear_combination h

end Complex
