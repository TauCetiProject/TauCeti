/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Recurrence
public import TauCeti.Analysis.SpecialFunctions.SchlafliIntegral.Amplitude
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Ring.Parity

/-!
# Explicit formulas for the spherical Bessel functions

Let `a_k(n + 1/2)` be Hankel's coefficients at a half-odd order (`TauCeti.hankelCoeff`); they are
`(n + k)! / (2^k k! (n - k)!)` for `k ≤ n` (`TauCeti.hankelCoeff_natCast_add_inv_two`) and vanish
for `k > n`. For `n ∈ ℕ` and `z ≠ 0` the seven spherical Bessel functions are finite sums of
elementary functions (DLMF 10.49.2–10.49.12):

`k_n(z) = (π/2) e^{−z} ∑_{k=0}^n a_k(n + 1/2) / z^{k+1}`,
`h⁽¹⁾_n(z) = e^{iz} ∑_{k=0}^n i^{k−n−1} a_k(n + 1/2) / z^{k+1}`,
`h⁽²⁾_n(z) = e^{−iz} ∑_{k=0}^n (−i)^{k−n−1} a_k(n + 1/2) / z^{k+1}`,
`j_n(z) = sin(z − nπ/2) ∑_{k ≤ n/2} (−1)^k a_{2k} / z^{2k+1}
  + cos(z − nπ/2) ∑_{k ≤ (n−1)/2} (−1)^k a_{2k+1} / z^{2k+2}`,
`y_n(z) = −cos(z − nπ/2) ∑_{k ≤ n/2} (−1)^k a_{2k} / z^{2k+1}
  + sin(z − nπ/2) ∑_{k ≤ (n−1)/2} (−1)^k a_{2k+1} / z^{2k+2}`,
`i⁽¹⁾_n(z) = ½ e^z ∑_{k=0}^n (−1)^k a_k / z^{k+1}
  + (−1)^{n+1} ½ e^{−z} ∑_{k=0}^n a_k / z^{k+1}`,
`i⁽²⁾_n(z) = ½ e^z ∑_{k=0}^n (−1)^k a_k / z^{k+1} + (−1)^n ½ e^{−z} ∑_{k=0}^n a_k / z^{k+1}`.

The formulas for `y_n` and `i⁽²⁾_n` also hold at `z = 0`, where both sides take the junk value
`0`; the other five fail there at `n = 0`. These half-odd orders are those at which Hankel's
expansions of `K_ν`, `H⁽¹⁾_ν` and `H⁽²⁾_ν` terminate, and the finite sums are the input for
the squares, cross-products and limiting forms of the spherical functions (DLMF 10.49–10.52).

## Implementation notes

The sum for `k_n` is proved by induction on `n`. At `n = 0` it is `k₀(z) = (π/2) e^{−z}/z`, at
`n = 1` it follows from `k₁ = −k₀′`, and the recurrence `k_{n+2} = k_n + ((2n + 3)/z) k_{n+1}`
(DLMF 10.51.4) becomes, coefficient by coefficient, the recurrence
`a_{k+1}(p + 2) = a_{k+1}(p) + 2(p + 1) a_k(p + 1)` of Hankel's coefficients in the order
(`TauCeti.hankelCoeff_add_two_succ`). The other six sums follow from it through the
interrelations `k_n(z) = −(π/2) iⁿ h⁽¹⁾_n(iz) = −(π/2) (−i)ⁿ h⁽²⁾_n(−iz)`,
`k_n = (−1)^{n+1} (π/2) (i⁽¹⁾_n − i⁽²⁾_n)` and `k_n(−z) = −(π/2) (i⁽¹⁾_n + i⁽²⁾_n)`, and from
`j_n = (h⁽¹⁾_n + h⁽²⁾_n)/2` and `y_n = (h⁽¹⁾_n − h⁽²⁾_n)/(2i)` after splitting the sums into even
and odd indices.

## Main results

* `Complex.modifiedSphericalBesselK_eq_sum`: DLMF 10.49.12;
* `Complex.sphericalHankelH1_eq_sum`, `Complex.sphericalHankelH2_eq_sum`: DLMF 10.49.6 and 10.49.7;
* `Complex.sphericalBesselJ_eq_sum`, `Complex.sphericalBesselY_eq_sum`: DLMF 10.49.2 and 10.49.4;
* `Complex.modifiedSphericalBesselI1_eq_sum`, `Complex.modifiedSphericalBesselI2_eq_sum`:
  DLMF 10.49.8 and 10.49.10;
* `Complex.sphericalBesselJ_one_eq_sin_div_sq_sub_cos_div`,
  `Complex.sphericalBesselJ_two_eq_mul_sin_sub_mul_cos`,
  `Complex.sphericalBesselY_one_eq_neg_cos_div_sq_sub_sin_div`,
  `Complex.sphericalBesselY_two_eq_mul_cos_sub_mul_sin`,
  `Complex.modifiedSphericalBesselI1_one_eq_neg_sinh_div_sq_add_cosh_div`,
  `Complex.modifiedSphericalBesselI1_two_eq_mul_sinh_sub_mul_cosh`,
  `Complex.modifiedSphericalBesselI2_one_eq_neg_cosh_div_sq_add_sinh_div`,
  `Complex.modifiedSphericalBesselI2_two_eq_mul_cosh_sub_mul_sinh`,
  `Complex.modifiedSphericalBesselK_one_eq_exp_neg_mul`,
  `Complex.modifiedSphericalBesselK_two_eq_exp_neg_mul`: the cases `n = 1, 2` of DLMF 10.49.3,
  10.49.5, 10.49.9, 10.49.11 and 10.49.13, at every `z` (through junk values at `z = 0`).

## References

* *NIST Digital Library of Mathematical Functions*, 10.49, <https://dlmf.nist.gov/10.49>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.6.9)–(4.6.12).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §10.3.2.
-/

public section

open Filter Finset TauCeti Topology
open scoped Real

namespace Complex

/-! ### Sums against Hankel's coefficients of half-odd order -/

/-- The sums `∑_{k=0}^{m} a_k(m + 1/2) / z^{k+1}` satisfy the three-term recurrence of `k_m`. -/
private theorem sum_hankelCoeff_add_two (n : ℕ) (z : ℂ) :
    ∑ k ∈ range (n + 2 + 1), hankelCoeff (((n + 2 : ℕ) : ℂ) + 1 / 2) k / z ^ (k + 1) =
      ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) +
        (2 * n + 3) / z *
          ∑ k ∈ range (n + 1 + 1), hankelCoeff (((n + 1 : ℕ) : ℂ) + 1 / 2) k / z ^ (k + 1) := by
  rw [← eventually_constant_sum (fun k hk => by
      rw [one_div, hankelCoeff_natCast_add_inv_two_of_lt (by omega), zero_div])
      (by omega : n + 1 ≤ n + 2 + 1),
    sum_range_succ' _ (n + 2), sum_range_succ' _ (n + 2), mul_sum, add_right_comm,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    have h := hankelCoeff_add_two_succ ((n : ℂ) + 1 / 2) k
    push_cast
    rw [show (n : ℂ) + 2 + 1 / 2 = (n : ℂ) + 1 / 2 + 2 by ring,
      show (n : ℂ) + 1 + 1 / 2 = (n : ℂ) + 1 / 2 + 1 by ring, h]
    field_simp
    ring
  · simp

/-! ### The modified spherical Bessel function `k_n` -/

/-- For `z ≠ 0`, `k₁(z) = (π/2) e^{−z} (1/z + 1/z²)` (DLMF 10.49.13). -/
@[simp] theorem modifiedSphericalBesselK_one_eq_exp_neg_mul (z : ℂ) :
    modifiedSphericalBesselK 1 z = π / 2 * cexp (-z) * (1 / z + 1 / z ^ 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselI1_def, modifiedSphericalBesselK_def]
  have hf : HasDerivAt (fun w => π / 2 * cexp (-w) / w)
      ((π / 2 * (cexp (-z) * -1) * z - π / 2 * cexp (-z) * 1) / z ^ 2) z :=
    (((hasDerivAt_neg z).cexp).const_mul _).div (hasDerivAt_id z) hz
  have heq : modifiedSphericalBesselK 0 =ᶠ[𝓝 z] fun w => π / 2 * cexp (-w) / w :=
    eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw =>
      modifiedSphericalBesselK_zero_eq_exp_neg_div hw
  have h := (hasDerivAt_modifiedSphericalBesselK 0 hz).unique (hf.congr_of_eventuallyEq heq)
  simp only [Nat.cast_zero, zero_div, zero_mul, zero_sub, zero_add] at h
  rw [← neg_neg (modifiedSphericalBesselK 1 z), h]
  field_simp
  ring

/-- For `z ≠ 0`, `k_n(z) = (π/2) e^{−z} ∑_{k=0}^n a_k(n + 1/2) / z^{k+1}` (DLMF 10.49.12). -/
theorem modifiedSphericalBesselK_eq_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselK n z =
      π / 2 * cexp (-z) * ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hz, div_eq_mul_inv, mul_assoc]
  | one =>
    rw [modifiedSphericalBesselK_one_eq_exp_neg_mul z]
    simp [sum_range_succ, hankelCoeff_one]
    norm_num
  | more n ih₀ ih₁ =>
    rw [eq_add_of_sub_eq (modifiedSphericalBesselK_add_two_sub_modifiedSphericalBesselK n hz),
      ih₀, ih₁, sum_hankelCoeff_add_two]
    push_cast
    ring

/-! ### The spherical Hankel functions -/

/-- A function `f` with `k_n(w) = −(π/2) uⁿ f(uw)` for all `w`, where `u² = −1`, is
`f(z) = e^{uz} ∑_{k=0}^n u^{k−n−1} a_k(n + 1/2) / z^{k+1}` for `z ≠ 0`. -/
private theorem eq_sum_of_modifiedSphericalBesselK_eq {n : ℕ} {u : ℂ} (hu : u ^ 2 = -1)
    {f : ℂ → ℂ} (hf : ∀ w, modifiedSphericalBesselK n w = -(π / 2) * u ^ n * f (u * w))
    {z : ℂ} (hz : z ≠ 0) :
    f z = cexp (u * z) * ∑ k ∈ range (n + 1),
      u ^ ((k : ℤ) - n - 1) * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) := by
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := hf (-u * z)
  rw [show u * (-u * z) = z by linear_combination (-z) * hu,
    modifiedSphericalBesselK_eq_sum n (mul_ne_zero (neg_ne_zero.2 hu0) hz),
    show -(-u * z) = u * z by ring] at h
  have hsum : ∑ k ∈ range (n + 1),
      u ^ ((k : ℤ) - n - 1) * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) =
        -(u ^ n)⁻¹ * ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / (-u * z) ^ (k + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have key : u ^ k * (-u) ^ (k + 1) = -u := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, show u * -u = 1 by linear_combination -hu, one_pow,
        one_mul]
    rw [show (k : ℤ) - n - 1 = k - ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hu0,
      zpow_natCast, zpow_natCast, mul_pow]
    have hnu : (-u) ^ (k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hu0)
    generalize hankelCoeff ((n : ℂ) + 1 / 2) k = a
    field_simp
    linear_combination (a * u ^ n) * key
  rw [hsum]
  generalize ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / (-u * z) ^ (k + 1) = S at h ⊢
  have h' : cexp (u * z) * S = -(u ^ n * f z) :=
    mul_left_cancel₀ (div_ne_zero hπ two_ne_zero) (by linear_combination h)
  field_simp
  linear_combination h'

/-- For `z ≠ 0`, `h⁽¹⁾_n(z) = e^{iz} ∑_{k=0}^n i^{k−n−1} a_k(n + 1/2) / z^{k+1}`
(DLMF 10.49.6). -/
theorem sphericalHankelH1_eq_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH1 n z = cexp (I * z) * ∑ k ∈ range (n + 1),
      I ^ ((k : ℤ) - n - 1) * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) :=
  eq_sum_of_modifiedSphericalBesselK_eq I_sq (modifiedSphericalBesselK_eq_sphericalHankelH1 n) hz

/-- For `z ≠ 0`, `h⁽²⁾_n(z) = e^{−iz} ∑_{k=0}^n (−i)^{k−n−1} a_k(n + 1/2) / z^{k+1}`
(DLMF 10.49.7). -/
theorem sphericalHankelH2_eq_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH2 n z = cexp (-I * z) * ∑ k ∈ range (n + 1),
      (-I) ^ ((k : ℤ) - n - 1) * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) :=
  eq_sum_of_modifiedSphericalBesselK_eq (by rw [neg_sq, I_sq])
    (fun w => by rw [modifiedSphericalBesselK_eq_sphericalHankelH2, neg_mul I w]) hz

/-! ### `j_n` and `y_n` -/

/-- For `u² = −1`, the sum `∑_{k=0}^n u^{k−n−1} a_k(n + 1/2) / z^{k+1}` splits into its even and
odd indices. -/
private theorem sum_zpow_mul_hankelCoeff_div {u : ℂ} (hu : u ^ 2 = -1) (n : ℕ) (z : ℂ) :
    ∑ k ∈ range (n + 1), u ^ ((k : ℤ) - n - 1) * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) =
      u ^ (-(n : ℤ) - 1) *
        (∑ k ∈ range (n / 2 + 1),
            (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1) +
          u * ∑ k ∈ range ((n + 1) / 2),
            (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)) := by
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
  have hpow (k : ℕ) : u ^ (2 * k) = (-1) ^ k := by rw [pow_mul, hu]
  have hext : ∑ k ∈ range (2 * (n + 1)),
      u ^ ((k : ℤ) - n - 1) * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) =
        ∑ k ∈ range (n + 1),
          u ^ ((k : ℤ) - n - 1) * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) :=
    eventually_constant_sum (fun k hk => by
      rw [one_div, hankelCoeff_natCast_add_inv_two_of_lt (by omega), mul_zero, zero_div]) (by omega)
  have hE : ∑ k ∈ range (n + 1),
      (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1) =
        ∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1) :=
    eventually_constant_sum (fun k hk => by
      rw [one_div, hankelCoeff_natCast_add_inv_two_of_lt (by omega), mul_zero, zero_div]) (by omega)
  have hO : ∑ k ∈ range (n + 1),
      (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2) =
        ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2) :=
    eventually_constant_sum (fun k hk => by
      rw [one_div, hankelCoeff_natCast_add_inv_two_of_lt (by omega), mul_zero, zero_div]) (by omega)
  rw [← hext, sum_range_two_mul, ← hE, ← hO, mul_sum, mul_add, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun k _ => ?_
  · rw [show ((2 * k : ℕ) : ℤ) - n - 1 = (2 * k : ℕ) + (-(n : ℤ) - 1) by ring, zpow_add₀ hu0,
      zpow_natCast, hpow]
    ring
  · rw [show ((2 * k + 1 : ℕ) : ℤ) - n - 1 = (2 * k + 1 : ℕ) + (-(n : ℤ) - 1) by ring,
      zpow_add₀ hu0, zpow_natCast, pow_succ, hpow]
    ring

/-- For `z ≠ 0`, `h⁽¹⁾_n` in terms of the even and odd parts of its sum. -/
private theorem sphericalHankelH1_eq_even_odd (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH1 n z = (sin (z - n * π / 2) - I * cos (z - n * π / 2)) *
      (∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1) +
        I * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)) := by
  -- `e^{iz} i^{−n−1} = e^{i(z − nπ/2 − π/2)} = sin(z − nπ/2) − i cos(z − nπ/2)`
  have hI : I ^ (-(n : ℤ) - 1) = cexp (((-(n : ℤ) - 1 : ℤ) : ℂ) * (π / 2 * I)) := by
    rw [exp_intCast_mul, exp_pi_div_two_mul_I]
  rw [sphericalHankelH1_eq_sum n hz, sum_zpow_mul_hankelCoeff_div I_sq, ← mul_assoc, hI,
    ← exp_add, show I * z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (π / 2 * I) =
      (z - n * π / 2 - π / 2) * I by push_cast; ring, exp_mul_I, cos_sub_pi_div_two,
    sin_sub_pi_div_two]
  ring

/-- For `z ≠ 0`, `h⁽²⁾_n` in terms of the even and odd parts of its sum. -/
private theorem sphericalHankelH2_eq_even_odd (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH2 n z = (sin (z - n * π / 2) + I * cos (z - n * π / 2)) *
      (∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1) +
        -I * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)) := by
  -- `e^{−iz} (−i)^{−n−1} = e^{−i(z − nπ/2 − π/2)} = sin(z − nπ/2) + i cos(z − nπ/2)`
  have hI : (-I) ^ (-(n : ℤ) - 1) = cexp (((-(n : ℤ) - 1 : ℤ) : ℂ) * -(π / 2 * I)) := by
    rw [exp_intCast_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [sphericalHankelH2_eq_sum n hz, sum_zpow_mul_hankelCoeff_div (by rw [neg_sq, I_sq]),
    ← mul_assoc, hI, ← exp_add, show -I * z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * -(π / 2 * I) =
      -(z - n * π / 2 - π / 2) * I by push_cast; ring, exp_mul_I, cos_neg, sin_neg,
    cos_sub_pi_div_two, sin_sub_pi_div_two]
  ring

/-- For `z ≠ 0`,
`j_n(z) = sin(z − nπ/2) ∑_{k ≤ n/2} (−1)^k a_{2k}(n + 1/2) / z^{2k+1}
  + cos(z − nπ/2) ∑_{k ≤ (n−1)/2} (−1)^k a_{2k+1}(n + 1/2) / z^{2k+2}` (DLMF 10.49.2). -/
theorem sphericalBesselJ_eq_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ n z =
      sin (z - n * π / 2) * ∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1) +
        cos (z - n * π / 2) * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2) := by
  have h := sphericalHankelH1_add_sphericalHankelH2 n z
  rw [sphericalHankelH1_eq_even_odd n hz, sphericalHankelH2_eq_even_odd n hz] at h
  set E := ∑ k ∈ range (n / 2 + 1),
    (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1)
  set O := ∑ k ∈ range ((n + 1) / 2),
    (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)
  linear_combination (-1 / 2) * h - cos (z - n * π / 2) * O * I_sq

/-- For `z ≠ 0`,
`y_n(z) = −cos(z − nπ/2) ∑_{k ≤ n/2} (−1)^k a_{2k}(n + 1/2) / z^{2k+1}
  + sin(z − nπ/2) ∑_{k ≤ (n−1)/2} (−1)^k a_{2k+1}(n + 1/2) / z^{2k+2}` (DLMF 10.49.4). -/
theorem sphericalBesselY_eq_sum (n : ℕ) (z : ℂ) :
    sphericalBesselY n z =
      -cos (z - n * π / 2) * ∑ k ∈ range (n / 2 + 1),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1) +
        sin (z - n * π / 2) * ∑ k ∈ range ((n + 1) / 2),
          (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := sphericalHankelH1_sub_sphericalHankelH2 n z
  rw [sphericalHankelH1_eq_even_odd n hz, sphericalHankelH2_eq_even_odd n hz] at h
  set E := ∑ k ∈ range (n / 2 + 1),
    (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k) / z ^ (2 * k + 1)
  set O := ∑ k ∈ range ((n + 1) / 2),
    (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)
  linear_combination (I / 2) * h +
    (sphericalBesselY n z + cos (z - n * π / 2) * E - sin (z - n * π / 2) * O) * I_sq

/-! ### `i⁽¹⁾_n` and `i⁽²⁾_n` -/

/-- For `z ≠ 0`, `i⁽¹⁾_n(z) + i⁽²⁾_n(z) = e^z ∑_{k=0}^n (−1)^k a_k(n + 1/2) / z^{k+1}`. -/
private theorem modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_eq_sum (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    modifiedSphericalBesselI1 n z + modifiedSphericalBesselI2 n z =
      cexp z * ∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) := by
  have hπ : (π : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero
  have h := modifiedSphericalBesselK_eq_sum n (neg_ne_zero.2 hz)
  have hsum : ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / (-z) ^ (k + 1) =
      -∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [neg_pow z, pow_succ (-1 : ℂ)]
    generalize hankelCoeff ((n : ℂ) + 1 / 2) k = a
    have hk : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    field_simp
    linear_combination a * hk
  rw [modifiedSphericalBesselK_neg, neg_neg, hsum] at h
  exact mul_left_cancel₀ hπ (by linear_combination -h)

/-- For `z ≠ 0`,
`i⁽¹⁾_n(z) − i⁽²⁾_n(z) = (−1)^{n+1} e^{−z} ∑_{k=0}^n a_k(n + 1/2) / z^{k+1}`. -/
private theorem modifiedSphericalBesselI1_sub_modifiedSphericalBesselI2_eq_sum (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z =
      (-1) ^ (n + 1) * cexp (-z) *
        ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) := by
  have hπ : (π : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero
  have h := modifiedSphericalBesselK_eq_sum n hz
  rw [modifiedSphericalBesselK_def] at h
  refine mul_left_cancel₀ hπ ?_
  linear_combination (-1) ^ (n + 1) * h -
    (π / 2 * (modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z)) *
      TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) (n + 1)

/-- For `z ≠ 0`,
`i⁽¹⁾_n(z) = ½ e^z ∑_{k=0}^n (−1)^k a_k(n + 1/2) / z^{k+1}
  + (−1)^{n+1} ½ e^{−z} ∑_{k=0}^n a_k(n + 1/2) / z^{k+1}` (DLMF 10.49.8). -/
theorem modifiedSphericalBesselI1_eq_sum (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselI1 n z =
      1 / 2 * cexp z *
          ∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) +
        (-1) ^ (n + 1) * (1 / 2) * cexp (-z) *
          ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) := by
  linear_combination (modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_eq_sum n hz +
    modifiedSphericalBesselI1_sub_modifiedSphericalBesselI2_eq_sum n hz) / 2

/-- For `z ≠ 0`,
`i⁽²⁾_n(z) = ½ e^z ∑_{k=0}^n (−1)^k a_k(n + 1/2) / z^{k+1}
  + (−1)^n ½ e^{−z} ∑_{k=0}^n a_k(n + 1/2) / z^{k+1}` (DLMF 10.49.10). -/
theorem modifiedSphericalBesselI2_eq_sum (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI2 n z =
      1 / 2 * cexp z *
          ∑ k ∈ range (n + 1), (-1) ^ k * hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) +
        (-1) ^ n * (1 / 2) * cexp (-z) *
          ∑ k ∈ range (n + 1), hankelCoeff ((n : ℂ) + 1 / 2) k / z ^ (k + 1) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  linear_combination (modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_eq_sum n hz -
    modifiedSphericalBesselI1_sub_modifiedSphericalBesselI2_eq_sum n hz) / 2

/-! ### The cases `n = 1` and `n = 2` -/

/-- For `z ≠ 0`, `j₁(z) = sin z / z² − cos z / z` (DLMF 10.49.3). -/
@[simp] theorem sphericalBesselJ_one_eq_sin_div_sq_sub_cos_div (z : ℂ) :
    sphericalBesselJ 1 z = sin z / z ^ 2 - cos z / z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sphericalBesselJ_def]
  rw [sphericalBesselJ_eq_sum 1 hz]
  simp [hankelCoeff_def, prod_range_succ, sin_sub_pi_div_two, cos_sub_pi_div_two]
  ring

/-- For `z ≠ 0`, `j₂(z) = (−1/z + 3/z³) sin z − (3/z²) cos z` (DLMF 10.49.3). -/
@[simp] theorem sphericalBesselJ_two_eq_mul_sin_sub_mul_cos (z : ℂ) :
    sphericalBesselJ 2 z = (-1 / z + 3 / z ^ 3) * sin z - 3 / z ^ 2 * cos z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sphericalBesselJ_def]
  rw [sphericalBesselJ_eq_sum 2 hz]
  simp [sum_range_succ, hankelCoeff_def, prod_range_succ,
    show (2 : ℂ) * π / 2 = π by ring, sin_sub_pi, cos_sub_pi]
  ring

/-- For `z ≠ 0`, `y₁(z) = −cos z / z² − sin z / z` (DLMF 10.49.5). -/
@[simp] theorem sphericalBesselY_one_eq_neg_cos_div_sq_sub_sin_div (z : ℂ) :
    sphericalBesselY 1 z = -cos z / z ^ 2 - sin z / z := by
  rw [sphericalBesselY_eq_sum 1 z]
  simp [hankelCoeff_def, prod_range_succ, sin_sub_pi_div_two, cos_sub_pi_div_two]
  ring

/-- For `z ≠ 0`, `y₂(z) = (1/z − 3/z³) cos z − (3/z²) sin z` (DLMF 10.49.5). -/
@[simp] theorem sphericalBesselY_two_eq_mul_cos_sub_mul_sin (z : ℂ) :
    sphericalBesselY 2 z = (1 / z - 3 / z ^ 3) * cos z - 3 / z ^ 2 * sin z := by
  rw [sphericalBesselY_eq_sum 2 z]
  simp [sum_range_succ, hankelCoeff_def, prod_range_succ,
    show (2 : ℂ) * π / 2 = π by ring, sin_sub_pi, cos_sub_pi]
  ring

/-- For `z ≠ 0`, `i⁽¹⁾₁(z) = −sinh z / z² + cosh z / z` (DLMF 10.49.9). -/
@[simp] theorem modifiedSphericalBesselI1_one_eq_neg_sinh_div_sq_add_cosh_div (z : ℂ) :
    modifiedSphericalBesselI1 1 z = -sinh z / z ^ 2 + cosh z / z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselI1_def]
  rw [modifiedSphericalBesselI1_eq_sum 1 hz]
  simp [sum_range_succ, hankelCoeff_def]
  linear_combination (1 / (2 * z ^ 2)) * two_sinh z - (1 / (2 * z)) * two_cosh z

/-- For `z ≠ 0`, `i⁽¹⁾₂(z) = (1/z + 3/z³) sinh z − (3/z²) cosh z` (DLMF 10.49.9). -/
@[simp] theorem modifiedSphericalBesselI1_two_eq_mul_sinh_sub_mul_cosh (z : ℂ) :
    modifiedSphericalBesselI1 2 z = (1 / z + 3 / z ^ 3) * sinh z - 3 / z ^ 2 * cosh z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselI1_def]
  rw [modifiedSphericalBesselI1_eq_sum 2 hz]
  simp [sum_range_succ, hankelCoeff_def, prod_range_succ]
  linear_combination (-(1 / z + 3 / z ^ 3) / 2) * two_sinh z + (3 / z ^ 2 / 2) * two_cosh z

/-- For `z ≠ 0`, `i⁽²⁾₁(z) = −cosh z / z² + sinh z / z` (DLMF 10.49.11). -/
@[simp] theorem modifiedSphericalBesselI2_one_eq_neg_cosh_div_sq_add_sinh_div (z : ℂ) :
    modifiedSphericalBesselI2 1 z = -cosh z / z ^ 2 + sinh z / z := by
  rw [modifiedSphericalBesselI2_eq_sum 1 z]
  simp [sum_range_succ, hankelCoeff_def]
  linear_combination (-(1 / z) / 2) * two_sinh z + (1 / z ^ 2 / 2) * two_cosh z

/-- For `z ≠ 0`, `i⁽²⁾₂(z) = (1/z + 3/z³) cosh z − (3/z²) sinh z` (DLMF 10.49.11). -/
@[simp] theorem modifiedSphericalBesselI2_two_eq_mul_cosh_sub_mul_sinh (z : ℂ) :
    modifiedSphericalBesselI2 2 z = (1 / z + 3 / z ^ 3) * cosh z - 3 / z ^ 2 * sinh z := by
  rw [modifiedSphericalBesselI2_eq_sum 2 z]
  simp [sum_range_succ, hankelCoeff_def, prod_range_succ]
  linear_combination (3 / z ^ 2 / 2) * two_sinh z - ((1 / z + 3 / z ^ 3) / 2) * two_cosh z

/-- For `z ≠ 0`, `k₂(z) = (π/2) e^{−z} (1/z + 3/z² + 3/z³)` (DLMF 10.49.13). -/
@[simp] theorem modifiedSphericalBesselK_two_eq_exp_neg_mul (z : ℂ) :
    modifiedSphericalBesselK 2 z = π / 2 * cexp (-z) * (1 / z + 3 / z ^ 2 + 3 / z ^ 3) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [modifiedSphericalBesselI1_def, modifiedSphericalBesselK_def]
  rw [modifiedSphericalBesselK_eq_sum 2 hz]
  simp [sum_range_succ, hankelCoeff_def, prod_range_succ]
  ring

end Complex
