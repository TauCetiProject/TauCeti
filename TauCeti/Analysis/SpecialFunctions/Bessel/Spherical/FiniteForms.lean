/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Hankel
public import TauCeti.Analysis.SpecialFunctions.SchlafliIntegral.Amplitude
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Recurrence

/-!
# Finite forms of the spherical Bessel functions

The spherical Bessel functions are finite combinations of elementary functions. With Hankel's
coefficients at half-integer order, `a_k = a_k(n + 1/2) = (n + k)! / (2ᵏ k! (n − k)!)` for `k ≤ n`
(`TauCeti.hankelCoeff`, `TauCeti.hankelCoeff_natCast_add_inv_two`), for every `z ≠ 0`,

`k_n(z) = (π/2) e^{−z} ∑_{k ≤ n} a_k / z^{k+1}`,
`h⁽¹⁾_n(z) = (−i)^{n+1} e^{iz} ∑_{k ≤ n} iᵏ a_k / z^{k+1}`,
`h⁽²⁾_n(z) = i^{n+1} e^{−iz} ∑_{k ≤ n} (−i)ᵏ a_k / z^{k+1}`,

and `i⁽¹⁾_n`, `i⁽²⁾_n`, `j_n`, `y_n` are the corresponding combinations in `e^{±z}`, or in
`sin(z − nπ/2)` and `cos(z − nπ/2)`. The formula for `k_n` is proved by induction on `n` from the
raising relation of `(−1)ⁿ k_n`, which on the sums is the shift relation
`a_{k+1}(p + 1) = a_{k+1}(p) + (p + k + 1/2) a_k(p)` (`TauCeti.hankelCoeff_add_one_succ`); the
others follow from it by the relations at `iz` and `−z`. The formulas for `y_n` and `i⁽²⁾_n`, and
those listed at the orders `1` and `2`, hold at `z = 0` too, where both sides are `0` because of
`1 / 0 = 0`.

## Main results

* `Complex.modifiedSphericalBesselK_eq_exp_mul_sum`: DLMF 10.49.12;
* `Complex.sphericalHankelH1_eq_exp_mul_sum`, `Complex.sphericalHankelH2_eq_exp_mul_sum`:
  DLMF 10.49.6 and 10.49.7;
* `Complex.modifiedSphericalBesselI1_eq_exp_mul_sum`,
  `Complex.modifiedSphericalBesselI2_eq_exp_mul_sum`: DLMF 10.49.8 and 10.49.10;
* `Complex.sphericalBesselJ_eq_sin_mul_sum`, `Complex.sphericalBesselY_eq_cos_mul_sum`:
  DLMF 10.49.2 and 10.49.4;
* `Complex.sphericalBesselJ_one`, `Complex.sphericalBesselJ_two`, `Complex.sphericalBesselY_one`,
  `Complex.sphericalBesselY_two`, `Complex.modifiedSphericalBesselI1_one`,
  `Complex.modifiedSphericalBesselI1_two`, `Complex.modifiedSphericalBesselI2_one`,
  `Complex.modifiedSphericalBesselI2_two`, `Complex.modifiedSphericalBesselK_one`,
  `Complex.modifiedSphericalBesselK_two`: the orders `1` and `2` (DLMF 10.49.3, 10.49.5, 10.49.9,
  10.49.11 and 10.49.13).

## References

* *NIST Digital Library of Mathematical Functions*, 10.49(i) and 10.49(ii),
  <https://dlmf.nist.gov/10.49>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.6.9)–(4.6.12).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §10.3.2.
-/

public section

open Finset TauCeti
open scoped Real

namespace Complex

/-! ### Exponential forms -/

/-- The step `n → n + 1` for the sums `S_n(z) = ∑_{k ≤ n} a_k(n + 1/2) / z^{k+1}`:
`S_{n+1} = S_n + (n/z) S_n − S_n′`, with `−S_n′` written out as the last sum. -/
private theorem sum_hankelCoeff_div_pow_succ (n : ℕ) (z : ℂ) :
    ∑ k ∈ range (n + 1 + 1), hankelCoeff ((n + 1 : ℕ) + 2⁻¹) k / z ^ (k + 1) =
      ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) +
        n / z * ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) +
        ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k * (k + 1) / z ^ (k + 2) := by
  -- the sum for `n` may be extended by its vanishing term `k = n + 1`
  have h₀ := sum_range_succ (fun k => hankelCoeff ((n : ℂ) + 2⁻¹) k / z ^ (k + 1)) (n + 1)
  rw [hankelCoeff_natCast_add_inv_two_of_lt n.lt_succ_self, zero_div, add_zero, sum_range_succ',
    hankelCoeff_zero] at h₀
  have h₁ : ∑ k ∈ range (n + 1), hankelCoeff ((n + 1 : ℕ) + 2⁻¹) (k + 1) / z ^ (k + 1 + 1) =
      ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) (k + 1) / z ^ (k + 1 + 1) +
        n / z * ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) +
        ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k * (k + 1) / z ^ (k + 2) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_succ, add_right_comm, hankelCoeff_add_one_succ]
    ring
  rw [sum_range_succ', h₁, hankelCoeff_zero]
  linear_combination h₀

/-- The exponential form `k_n(z) = (π/2) e^{−z} ∑_{k ≤ n} a_k(n + 1/2) / z^{k+1}` for `z ≠ 0`
(DLMF 10.49.12). -/
theorem modifiedSphericalBesselK_eq_exp_mul_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselK n z =
      π / 2 * cexp (-z) * ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
  induction n generalizing z with
  | zero => simp [hz, div_eq_mul_inv]
  | succ n ih =>
    have hS : HasDerivAt (fun w => ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / w ^ (k + 1))
        (-∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k * (k + 1) / z ^ (k + 2)) z := by
      rw [← sum_neg_distrib]
      refine HasDerivAt.fun_sum fun k _ => ?_
      refine ((hasDerivAt_pow (k + 1) z).fun_inv (pow_ne_zero _ hz) |>.const_mul
        (hankelCoeff (n + 2⁻¹) k)).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    have hE : HasDerivAt (fun w : ℂ => π / 2 * cexp (-w)) (-(π / 2 * cexp (-z))) z :=
      ((hasDerivAt_neg z).cexp.const_mul (π / 2 : ℂ)).congr_deriv (by ring)
    -- differentiate the formula for `n` and compare with the raising relation
    have h := (isSphericalBesselFamily_neg_one_pow_mul_modifiedSphericalBesselK.hasDerivAt n hz
      ).unique (((hE.fun_mul hS).const_mul ((-1) ^ n)).congr_of_eventuallyEq (by
        filter_upwards [eventually_ne_nhds hz] with w hw
        rw [ih hw]))
    rw [ih hz] at h
    rw [sum_hankelCoeff_div_pow_succ]
    refine mul_left_cancel₀ (pow_ne_zero (n + 1) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) ?_
    linear_combination h

/-- The exponential form `h⁽¹⁾_n(z) = (−i)^{n+1} e^{iz} ∑_{k ≤ n} iᵏ a_k(n + 1/2) / z^{k+1}` for
`z ≠ 0` (DLMF 10.49.6). -/
theorem sphericalHankelH1_eq_exp_mul_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH1 n z = (-I) ^ (n + 1) * cexp (I * z) *
      ∑ k ∈ range (n + 1), I ^ k * hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
  have h := modifiedSphericalBesselK_eq_sphericalHankelH1 n (-I * z)
  rw [modifiedSphericalBesselK_eq_exp_mul_sum n (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz),
    ← mul_assoc I, mul_neg, I_mul_I, neg_neg, one_mul, neg_mul, neg_neg] at h
  have hS : ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / (-(I * z)) ^ (k + 1) =
      I * ∑ k ∈ range (n + 1), I ^ k * hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← neg_mul, ← inv_I, mul_pow, inv_pow, ← div_div, div_inv_eq_mul, pow_succ']
    ring
  have hI : (-I) ^ n * I ^ n = 1 := by rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  rw [hS] at h
  refine mul_left_cancel₀ (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero) ?_
  linear_combination (-I) ^ n * h - (π / 2 * sphericalHankelH1 n z) * hI

/-- The exponential form `h⁽²⁾_n(z) = i^{n+1} e^{−iz} ∑_{k ≤ n} (−i)ᵏ a_k(n + 1/2) / z^{k+1}` for
`z ≠ 0` (DLMF 10.49.7). -/
theorem sphericalHankelH2_eq_exp_mul_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH2 n z = I ^ (n + 1) * cexp (-(I * z)) *
      ∑ k ∈ range (n + 1), (-I) ^ k * hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
  have h := sphericalHankelH2_neg n (-z)
  rw [neg_neg, sphericalHankelH1_eq_exp_mul_sum n (neg_ne_zero.2 hz), mul_neg] at h
  rw [h, neg_pow I (n + 1), pow_succ (-1 : ℂ), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [neg_pow z, neg_pow I, pow_succ (-1 : ℂ) k, div_eq_mul_inv, mul_inv, mul_inv, ← inv_pow,
    inv_neg_one]
  have hn := neg_one_pow_mul_neg_one_pow (α := ℂ) n
  linear_combination ((-1) ^ k * I ^ (n + 1) * cexp (-(I * z)) * I ^ k * hankelCoeff (n + 2⁻¹) k *
    (z ^ (k + 1))⁻¹) * hn

/-- The exponential form of `i⁽¹⁾_n(z) + i⁽²⁾_n(z) = −(2/π) k_n(−z)`. -/
private theorem modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_eq_exp_mul_sum (n : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselI1 n z + modifiedSphericalBesselI2 n z =
      cexp z * ∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
  have h := modifiedSphericalBesselK_neg n z
  rw [modifiedSphericalBesselK_eq_exp_mul_sum n (neg_ne_zero.2 hz), neg_neg] at h
  have hS : ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / (-z) ^ (k + 1) =
      -∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [neg_pow z, pow_succ (-1 : ℂ) k, div_eq_mul_inv, mul_inv, mul_inv, ← inv_pow, inv_neg_one]
    ring
  rw [hS] at h
  refine mul_left_cancel₀ (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero) ?_
  linear_combination h

/-- The exponential form of `i⁽²⁾_n(z) − i⁽¹⁾_n(z) = (−1)ⁿ (2/π) k_n(z)`. -/
private theorem modifiedSphericalBesselI2_sub_modifiedSphericalBesselI1_eq_exp_mul_sum (n : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselI2 n z - modifiedSphericalBesselI1 n z =
      (-1) ^ n * (cexp (-z) * ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / z ^ (k + 1)) := by
  have h := neg_one_pow_mul_modifiedSphericalBesselK n z
  rw [modifiedSphericalBesselK_eq_exp_mul_sum n hz] at h
  refine mul_left_cancel₀ (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero) ?_
  linear_combination -h

/-- The exponential form
`i⁽¹⁾_n(z) = ½ e^z ∑_{k ≤ n} (−1)ᵏ a_k(n + 1/2) / z^{k+1} +
(−1)^{n+1} ½ e^{−z} ∑_{k ≤ n} a_k(n + 1/2) / z^{k+1}` for `z ≠ 0` (DLMF 10.49.8). -/
theorem modifiedSphericalBesselI1_eq_exp_mul_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselI1 n z =
      cexp z / 2 * ∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) +
        (-1) ^ (n + 1) * (cexp (-z) / 2) *
          ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
  linear_combination
    (modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_eq_exp_mul_sum n hz -
      modifiedSphericalBesselI2_sub_modifiedSphericalBesselI1_eq_exp_mul_sum n hz) / 2

/-- The exponential form
`i⁽²⁾_n(z) = ½ e^z ∑_{k ≤ n} (−1)ᵏ a_k(n + 1/2) / z^{k+1} +
(−1)ⁿ ½ e^{−z} ∑_{k ≤ n} a_k(n + 1/2) / z^{k+1}` (DLMF 10.49.10).
At `z = 0` both sides are `0`. -/
theorem modifiedSphericalBesselI2_eq_exp_mul_sum (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI2 n z =
      cexp z / 2 * ∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) +
        (-1) ^ n * (cexp (-z) / 2) *
          ∑ k ∈ range (n + 1), hankelCoeff (n + 2⁻¹) k / z ^ (k + 1) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  linear_combination
    (modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_eq_exp_mul_sum n hz +
      modifiedSphericalBesselI2_sub_modifiedSphericalBesselI1_eq_exp_mul_sum n hz) / 2

/-! ### Trigonometric forms -/

/-- A sum `∑_{k ≤ n} cᵏ b_k / z^{k+1}` with `c² = −1`, split into even and odd `k`. -/
private theorem sum_pow_mul_div_pow_eq_add (b : ℕ → ℂ) (n : ℕ) {c : ℂ} (hc : c ^ 2 = -1) (z : ℂ) :
    ∑ k ∈ range (n + 1), c ^ k * b k / z ^ (k + 1) =
      ∑ k ∈ range (n / 2 + 1), (-1) ^ k * b (2 * k) / z ^ (2 * k + 1) +
        c * ∑ k ∈ range ((n + 1) / 2), (-1) ^ k * b (2 * k + 1) / z ^ (2 * k + 2) := by
  have he (k : ℕ) : c ^ (2 * k) = (-1) ^ k := by rw [pow_mul, hc]
  have ho (k : ℕ) : c ^ (2 * k + 1) = c * (-1) ^ k := by rw [pow_succ', he]
  rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
  · rw [sum_range_two_mul_add_one, show 2 * m / 2 + 1 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega]
    simp only [he, ho, mul_sum, mul_assoc, mul_div_assoc, add_assoc, Nat.reduceAdd]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul,
      show (2 * m + 1) / 2 + 1 = m + 1 by omega, show 2 * (m + 1) / 2 = m + 1 by omega]
    simp only [he, ho, mul_sum, mul_assoc, mul_div_assoc, add_assoc, Nat.reduceAdd]

/-- `(−i)ⁿ e^{iz} = e^{i(z − nπ/2)}`, in terms of cosine and sine. -/
private theorem neg_I_pow_mul_exp (n : ℕ) (z : ℂ) :
    (-I) ^ n * cexp (I * z) = cos (z - n * π / 2) + sin (z - n * π / 2) * I := by
  rw [cos_add_sin_I, show (z - n * π / 2) * I = n * (-(π / 2 * I)) + I * z by ring, exp_add,
    exp_natCast_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]

/-- `iⁿ e^{−iz} = e^{−i(z − nπ/2)}`, in terms of cosine and sine. -/
private theorem I_pow_mul_exp_neg (n : ℕ) (z : ℂ) :
    I ^ n * cexp (-(I * z)) = cos (z - n * π / 2) - sin (z - n * π / 2) * I := by
  rw [cos_sub_sin_I, show -(z - n * π / 2) * I = n * (π / 2 * I) + -(I * z) by ring, exp_add,
    exp_natCast_mul, exp_pi_div_two_mul_I]

/-- `h⁽¹⁾_n(z) = (sin θ − i cos θ) (A + i B)` with `θ = z − nπ/2` and `A`, `B` the sums
over even and odd indices. -/
private theorem sphericalHankelH1_eq_sin_sub_mul (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH1 n z = (sin (z - n * π / 2) - I * cos (z - n * π / 2)) *
      (∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k) / z ^ (2 * k + 1) +
        I * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k + 1) / z ^ (2 * k + 2)) := by
  rw [sphericalHankelH1_eq_exp_mul_sum n hz, pow_succ', mul_assoc (-I), neg_I_pow_mul_exp,
    sum_pow_mul_div_pow_eq_add _ _ I_sq]
  generalize ∑ k ∈ range (n / 2 + 1), (_ : ℂ) = A
  generalize ∑ k ∈ range ((n + 1) / 2), (_ : ℂ) = B
  linear_combination (-sin (z - n * π / 2) * (A + I * B)) * I_sq

/-- `h⁽²⁾_n(z) = (sin θ + i cos θ) (A − i B)` with `θ = z − nπ/2` and `A`, `B` the sums
over even and odd indices. -/
private theorem sphericalHankelH2_eq_sin_add_mul (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH2 n z = (sin (z - n * π / 2) + I * cos (z - n * π / 2)) *
      (∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k) / z ^ (2 * k + 1) -
        I * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k + 1) / z ^ (2 * k + 2)) := by
  rw [sphericalHankelH2_eq_exp_mul_sum n hz, pow_succ', mul_assoc I, I_pow_mul_exp_neg,
    sum_pow_mul_div_pow_eq_add _ _ (by rw [neg_sq, I_sq])]
  generalize ∑ k ∈ range (n / 2 + 1), (_ : ℂ) = A
  generalize ∑ k ∈ range ((n + 1) / 2), (_ : ℂ) = B
  linear_combination (-sin (z - n * π / 2) * (A - I * B)) * I_sq

/-- The trigonometric form
`j_n(z) = sin(z − nπ/2) ∑_{k ≤ n/2} (−1)ᵏ a_{2k}(n + 1/2) / z^{2k+1} +
cos(z − nπ/2) ∑_{k < ⌊(n+1)/2⌋} (−1)ᵏ a_{2k+1}(n + 1/2) / z^{2k+2}` for `z ≠ 0` (DLMF 10.49.2). -/
theorem sphericalBesselJ_eq_sin_mul_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ n z =
      sin (z - n * π / 2) * ∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k) / z ^ (2 * k + 1) +
        cos (z - n * π / 2) * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k + 1) / z ^ (2 * k + 2) := by
  have h := sphericalHankelH1_add_sphericalHankelH2 n z
  rw [sphericalHankelH1_eq_sin_sub_mul n hz, sphericalHankelH2_eq_sin_add_mul n hz] at h
  generalize ∑ k ∈ range (n / 2 + 1), (_ : ℂ) = A at h ⊢
  generalize ∑ k ∈ range ((n + 1) / 2), (_ : ℂ) = B at h ⊢
  linear_combination (-1 / 2 : ℂ) * h - cos (z - n * π / 2) * B * I_sq

/-- The trigonometric form
`y_n(z) = −cos(z − nπ/2) ∑_{k ≤ n/2} (−1)ᵏ a_{2k}(n + 1/2) / z^{2k+1} +
sin(z − nπ/2) ∑_{k < ⌊(n+1)/2⌋} (−1)ᵏ a_{2k+1}(n + 1/2) / z^{2k+2}` (DLMF 10.49.4).
At `z = 0` both sides are `0`. -/
theorem sphericalBesselY_eq_cos_mul_sum (n : ℕ) (z : ℂ) :
    sphericalBesselY n z =
      -cos (z - n * π / 2) * ∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k) / z ^ (2 * k + 1) +
        sin (z - n * π / 2) * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff (n + 2⁻¹) (2 * k + 1) / z ^ (2 * k + 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := sphericalHankelH1_sub_sphericalHankelH2 n z
  rw [sphericalHankelH1_eq_sin_sub_mul n hz, sphericalHankelH2_eq_sin_add_mul n hz] at h
  generalize ∑ k ∈ range (n / 2 + 1), (_ : ℂ) = A at h ⊢
  generalize ∑ k ∈ range ((n + 1) / 2), (_ : ℂ) = B at h ⊢
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  linear_combination -h

/-! ### The orders one and two -/

/-- `j₁(z) = sin z / z² − cos z / z` (DLMF 10.49.3). At `z = 0` both sides are `0`. -/
theorem sphericalBesselJ_one (z : ℂ) :
    sphericalBesselJ 1 z = sin z / z ^ 2 - cos z / z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sphericalBesselJ_def]
  rw [sphericalBesselJ_eq_sin_mul_sum 1 hz]
  norm_num [hankelCoeff_one, sin_sub_pi_div_two, cos_sub_pi_div_two]
  ring

/-- `y₁(z) = −cos z / z² − sin z / z` (DLMF 10.49.5). At `z = 0` both sides are `0`. -/
theorem sphericalBesselY_one (z : ℂ) :
    sphericalBesselY 1 z = -cos z / z ^ 2 - sin z / z := by
  rw [sphericalBesselY_eq_cos_mul_sum]
  norm_num [hankelCoeff_one, sin_sub_pi_div_two, cos_sub_pi_div_two]
  ring

/-- `i⁽¹⁾₁(z) = −sinh z / z² + cosh z / z` (DLMF 10.49.9). At `z = 0` both sides are `0`. -/
theorem modifiedSphericalBesselI1_one (z : ℂ) :
    modifiedSphericalBesselI1 1 z = -sinh z / z ^ 2 + cosh z / z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselI1_def]
  rw [modifiedSphericalBesselI1_eq_exp_mul_sum 1 hz, sinh, cosh]
  norm_num [hankelCoeff_one, sum_range_succ]
  ring

/-- `i⁽²⁾₁(z) = −cosh z / z² + sinh z / z` (DLMF 10.49.11). At `z = 0` both sides are `0`. -/
theorem modifiedSphericalBesselI2_one (z : ℂ) :
    modifiedSphericalBesselI2 1 z = -cosh z / z ^ 2 + sinh z / z := by
  rw [modifiedSphericalBesselI2_eq_exp_mul_sum, sinh, cosh]
  norm_num [hankelCoeff_one, sum_range_succ]
  ring

/-- `k₁(z) = (π/2) e^{−z} (1/z + 1/z²)` (DLMF 10.49.13). At `z = 0` both sides are `0`. -/
theorem modifiedSphericalBesselK_one (z : ℂ) :
    modifiedSphericalBesselK 1 z = π / 2 * cexp (-z) * (1 / z + 1 / z ^ 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselK_def, modifiedSphericalBesselI1_def]
  rw [modifiedSphericalBesselK_eq_exp_mul_sum 1 hz]
  norm_num [hankelCoeff_one, sum_range_succ]

/-- `j₂(z) = (−1/z + 3/z³) sin z − (3/z²) cos z` (DLMF 10.49.3). At `z = 0` both sides are `0`. -/
theorem sphericalBesselJ_two (z : ℂ) :
    sphericalBesselJ 2 z = (-1 / z + 3 / z ^ 3) * sin z - 3 / z ^ 2 * cos z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sphericalBesselJ_def]
  have h := isSphericalBesselFamily_sphericalBesselJ.sub_mul_add_two 0 hz
  rw [Nat.cast_zero, zero_add, zero_add, sphericalBesselJ_one,
    sphericalBesselJ_zero_eq_sin_div hz] at h
  linear_combination h

/-- `y₂(z) = (1/z − 3/z³) cos z − (3/z²) sin z` (DLMF 10.49.5). At `z = 0` both sides are `0`. -/
theorem sphericalBesselY_two (z : ℂ) :
    sphericalBesselY 2 z = (1 / z - 3 / z ^ 3) * cos z - 3 / z ^ 2 * sin z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := isSphericalBesselFamily_sphericalBesselY.sub_mul_add_two 0 hz
  rw [Nat.cast_zero, zero_add, zero_add, sphericalBesselY_one,
    sphericalBesselY_zero_eq_neg_cos_div] at h
  linear_combination h

/-- `i⁽¹⁾₂(z) = (1/z + 3/z³) sinh z − (3/z²) cosh z` (DLMF 10.49.9). At `z = 0` both sides are `0`.
-/
theorem modifiedSphericalBesselI1_two (z : ℂ) :
    modifiedSphericalBesselI1 2 z = (1 / z + 3 / z ^ 3) * sinh z - 3 / z ^ 2 * cosh z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselI1_def]
  have h := isSphericalBesselFamily_modifiedSphericalBesselI1.sub_mul_add_two 0 hz
  rw [Nat.cast_zero, zero_add, zero_add, modifiedSphericalBesselI1_one,
    modifiedSphericalBesselI1_zero_eq_sinh_div hz] at h
  linear_combination -h

/-- `i⁽²⁾₂(z) = (1/z + 3/z³) cosh z − (3/z²) sinh z` (DLMF 10.49.11). At `z = 0` both sides are `0`.
-/
theorem modifiedSphericalBesselI2_two (z : ℂ) :
    modifiedSphericalBesselI2 2 z = (1 / z + 3 / z ^ 3) * cosh z - 3 / z ^ 2 * sinh z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := isSphericalBesselFamily_modifiedSphericalBesselI2.sub_mul_add_two 0 hz
  rw [Nat.cast_zero, zero_add, zero_add, modifiedSphericalBesselI2_one,
    modifiedSphericalBesselI2_zero_eq_cosh_div] at h
  linear_combination -h

/-- `k₂(z) = (π/2) e^{−z} (1/z + 3/z² + 3/z³)` (DLMF 10.49.13). At `z = 0` both sides are `0`. -/
theorem modifiedSphericalBesselK_two (z : ℂ) :
    modifiedSphericalBesselK 2 z = π / 2 * cexp (-z) * (1 / z + 3 / z ^ 2 + 3 / z ^ 3) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselK_def, modifiedSphericalBesselI1_def]
  have h := isSphericalBesselFamily_neg_one_pow_mul_modifiedSphericalBesselK.sub_mul_add_two 0 hz
  rw [Nat.cast_zero, zero_add, zero_add, modifiedSphericalBesselK_one,
    modifiedSphericalBesselK_zero_eq_exp_neg_div hz] at h
  linear_combination -h

end Complex
