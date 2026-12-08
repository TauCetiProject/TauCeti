/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.Generating

/-!
# The generating function of the modified Bessel functions `I_n`

For `t ≠ 0` and every complex `z`, the modified Bessel functions of integer order are the Laurent
coefficients of `e^{z(t + t⁻¹)/2}`:

`∑_{m ∈ ℤ} tᵐ I_m(z) = e^{z(t + t⁻¹)/2}`  (DLMF 10.35.1),

with absolute convergence. It follows from the generating function of the `J_m` and the
connection formula `J_n(iz) = iⁿ I_n(z)` at integer order, which holds for every `z`. At
`t = e^{iθ}`, and from the Jacobi–Anger series of the `J_m` at `iz`, this gives for all complex
`z` and `θ`

* `e^{z cos θ} = I₀(z) + 2 ∑_{k ≥ 1} cos kθ I_k(z)`  (DLMF 10.35.2),
* `cosh(z cos θ) = I₀(z) + 2 ∑_{k ≥ 1} cos 2kθ I_{2k}(z)` and
  `sinh(z cos θ) = 2 ∑_{k ≥ 0} cos (2k + 1)θ I_{2k+1}(z)`, the even and odd parts of 10.35.2,
* `cosh(z sin θ) = I₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ cos 2kθ I_{2k}(z)` and
  `sinh(z sin θ) = 2 ∑_{k ≥ 0} (−1)ᵏ sin (2k + 1)θ I_{2k+1}(z)`, whose sum is DLMF 10.35.3,

and at `θ = 0` and `θ = π` the series DLMF 10.35.4–10.35.6 for `1`, `e^{±z}`, `cosh z` and
`sinh z`.

## Main results

* `Complex.besselJ_int_I_mul`: `J_n(iz) = iⁿ I_n(z)` for every integer `n` and every `z`
  (DLMF 10.27.6 at integer order).
* `Complex.hasSum_besselI_generating`: the generating function (DLMF 10.35.1).
* `Complex.summable_norm_besselI_int`: `∑_{m ∈ ℤ} ‖I_m(z)‖ < ∞`.
* `Complex.hasSum_exp_mul_I_mul_besselI`: `e^{z cos θ} = ∑_{m ∈ ℤ} e^{imθ} I_m(z)`.
* `Complex.hasSum_cos_mul_besselI`: DLMF 10.35.2.
* `Complex.hasSum_cos_mul_besselI_even`, `Complex.hasSum_cos_mul_besselI_odd`: the even and odd
  parts of DLMF 10.35.2.
* `Complex.hasSum_neg_one_pow_mul_cos_mul_besselI_even`,
  `Complex.hasSum_neg_one_pow_mul_sin_mul_besselI_odd`,
  `Complex.hasSum_neg_one_pow_mul_sin_add_cos_mul_besselI`: DLMF 10.35.3 and its even and odd
  parts.
* `Complex.hasSum_neg_one_pow_mul_besselI_even`: DLMF 10.35.4.
* `Complex.hasSum_besselI_succ`, `Complex.hasSum_neg_one_pow_mul_besselI_succ`: DLMF 10.35.5.
* `Complex.hasSum_besselI_even`, `Complex.hasSum_besselI_odd`: DLMF 10.35.6.

The connection formula and the generating function are adapted from `besselI_int_eq`,
`hasSum_besselI_generating_function` and `hasSum_besselI_cos` in `DLMF/Bessel/Elementary.lean` of
B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>.

## References

* NIST *Digital Library of Mathematical Functions*, §10.35, <https://dlmf.nist.gov/10.35>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 2, Ex. 10.3,
  p. 61.
-/

public section

noncomputable section

open scoped Nat Real

namespace Complex

/-- `J_n(iz) = iⁿ I_n(z)` for every integer `n` and every complex `z` (DLMF 10.27.6 at integer
order, where no restriction on the argument of `z` is needed). -/
theorem besselJ_int_I_mul (n : ℤ) (z : ℂ) : besselJ n (I * z) = I ^ n * besselI n z := by
  simp only [besselJ_def, besselI_def, mul_div_assoc, mul_pow, I_sq, neg_one_mul, neg_neg,
    cpow_intCast, mul_zpow, mul_assoc]

/-- `J_n(iz) = iⁿ I_n(z)` for every natural number `n` and every complex `z`. -/
theorem besselJ_natCast_I_mul (n : ℕ) (z : ℂ) : besselJ n (I * z) = I ^ n * besselI n z := by
  simpa only [Int.cast_natCast, zpow_natCast] using besselJ_int_I_mul n z

/-- The generating function of the modified Bessel functions of integer order (DLMF 10.35.1):
for every complex `z` and `t ≠ 0`, `∑_{m ∈ ℤ} tᵐ I_m(z) = e^{z(t + t⁻¹)/2}`, with absolute
convergence. -/
theorem hasSum_besselI_generating (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun m : ℤ => t ^ m * besselI m z) (cexp (z / 2 * (t + t⁻¹))) := by
  have h := hasSum_besselJ_generating (I * z) (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ht)
  -- `(-it)ᵐ J_m(iz) = tᵐ I_m(z)` and `(iz/2)(-it - (-it)⁻¹) = (z/2)(t + t⁻¹)`.
  have harg : I * z / 2 * (-I * t - (-I * t)⁻¹) = z / 2 * (t + t⁻¹) := by
    rw [mul_inv, inv_neg, inv_I, neg_neg]
    linear_combination (-(z / 2 * (t + t⁻¹))) * I_sq
  rw [harg] at h
  refine h.congr_fun fun m => ?_
  have hI : (-I) ^ m * I ^ m = 1 := by
    rw [← mul_zpow, neg_mul, I_mul_I, neg_neg, one_zpow]
  rw [besselJ_int_I_mul, mul_zpow]
  linear_combination (-(t ^ m * besselI m z)) * hI

/-- The modified Bessel functions of integer order are absolutely summable:
`∑_{m ∈ ℤ} ‖I_m(z)‖ < ∞`. -/
theorem summable_norm_besselI_int (z : ℂ) : Summable fun m : ℤ => ‖besselI m z‖ :=
  summable_norm_iff.2 (by simpa using (hasSum_besselI_generating z one_ne_zero).summable)

/-- The bilateral exponential series of the `I_m`: for all complex `z` and `θ`,
`e^{z cos θ} = ∑_{m ∈ ℤ} e^{imθ} I_m(z)`. -/
theorem hasSum_exp_mul_I_mul_besselI (z θ : ℂ) :
    HasSum (fun m : ℤ => exp (m * θ * I) * besselI m z) (exp (z * cos θ)) := by
  have h := hasSum_besselI_generating z (exp_ne_zero (θ * I))
  have harg : z / 2 * (exp (θ * I) + exp (-(θ * I))) = z * cos θ := by
    have hc := two_cos θ
    rw [neg_mul] at hc
    linear_combination (-(z / 2)) * hc
  rw [← exp_neg, harg] at h
  refine h.congr_fun fun m => ?_
  rw [← exp_intCast_mul, mul_assoc]

/-- The cosine series of the `I_k` (DLMF 10.35.2): for all complex `z` and `θ`,
`e^{z cos θ} = I₀(z) + 2 ∑_{k ≥ 1} cos kθ I_k(z)`. -/
theorem hasSum_cos_mul_besselI (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((k + 1) * θ) * besselI (k + 1) z))
      (exp (z * cos θ) - besselI 0 z) := by
  have h := (hasSum_exp_mul_I_mul_besselI z θ).nat_add_neg
  -- The terms at `n` and `-n` add up to `2 cos nθ I_n(z)`, since `I_{-n} = I_n`.
  have hpair (n : ℕ) : exp ((n : ℤ) * θ * I) * besselI (n : ℤ) z +
      exp ((-n : ℤ) * θ * I) * besselI ((-n : ℤ) : ℂ) z = 2 * (cos (n * θ) * besselI n z) := by
    have hc := two_cos (n * θ)
    rw [show -((n : ℂ) * θ) * I = -(n : ℂ) * θ * I by ring] at hc
    rw [Int.cast_neg, besselI_neg_int, Int.cast_natCast]
    linear_combination (-(besselI n z)) * hc
  simp only [hpair, Int.cast_zero, zero_mul, exp_zero, one_mul] at h
  convert (hasSum_nat_add_iff' 1).2 h using 1
  · funext k
    push_cast
    ring
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, cos_zero, one_mul]
    ring

/-- The even part of DLMF 10.35.2: for all complex `z` and `θ`,
`cosh(z cos θ) = I₀(z) + 2 ∑_{k ≥ 1} cos 2kθ I_{2k}(z)`. At `θ = 0` it is the first series of
DLMF 10.35.6. -/
theorem hasSum_cos_mul_besselI_even (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((2 * k + 2) * θ) * besselI (2 * k + 2) z))
      (cosh (z * cos θ) - besselI 0 z) := by
  have h := hasSum_neg_one_pow_mul_cos_mul_besselJ_even (I * z) θ
  have h0 := besselJ_natCast_I_mul 0 z
  rw [Nat.cast_zero, pow_zero, one_mul] at h0
  have hcos : cos (I * z * cos θ) = cosh (z * cos θ) := by
    rw [← cos_mul_I, mul_comm I, mul_right_comm]
  rw [h0, hcos] at h
  refine h.congr_fun fun k => ?_
  have hk := besselJ_natCast_I_mul (2 * (k + 1)) z
  rw [pow_mul, I_sq] at hk
  push_cast at hk
  rw [mul_add, mul_one] at hk
  rw [hk]
  have hsq : ((-1 : ℂ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-(2 * cos ((2 * k + 2) * θ) * besselI (2 * k + 2) z)) * hsq

/-- The odd part of DLMF 10.35.2: for all complex `z` and `θ`,
`sinh(z cos θ) = 2 ∑_{k ≥ 0} cos (2k + 1)θ I_{2k+1}(z)`. At `θ = 0` it is the second series of
DLMF 10.35.6. -/
theorem hasSum_cos_mul_besselI_odd (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((2 * k + 1) * θ) * besselI (2 * k + 1) z))
      (sinh (z * cos θ)) := by
  have h := (hasSum_neg_one_pow_mul_cos_mul_besselJ_odd (I * z) θ).mul_left (-I)
  have hsin : sin (I * z * cos θ) = sinh (z * cos θ) * I := by
    rw [← sin_mul_I, mul_comm I, mul_right_comm]
  rw [hsin] at h
  convert h using 1
  · funext k
    have hk := besselJ_natCast_I_mul (2 * k + 1) z
    rw [pow_succ, pow_mul, I_sq] at hk
    push_cast at hk
    rw [hk]
    have hsq : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (2 * cos ((2 * k + 1) * θ) * besselI (2 * k + 1) z) *
      ((-1) ^ k * (-1) ^ k * I_sq - hsq)
  · linear_combination sinh (z * cos θ) * I_sq

/-- The even part of DLMF 10.35.3: for all complex `z` and `θ`,
`cosh(z sin θ) = I₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ cos 2kθ I_{2k}(z)`. At `θ = 0` it is DLMF 10.35.4. -/
theorem hasSum_neg_one_pow_mul_cos_mul_besselI_even (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * cos ((2 * k + 2) * θ) * besselI (2 * k + 2) z))
      (cosh (z * sin θ) - besselI 0 z) := by
  have h := hasSum_cos_mul_besselI_even z (π / 2 - θ)
  rw [cos_pi_div_two_sub] at h
  refine h.congr_fun fun k => ?_
  -- `(2k + 2)(π/2 - θ) = (k + 1)π - (2k + 2)θ`, and `cos` is `π`-antiperiodic.
  have harg : (2 * k + 2) * (π / 2 - θ) = ((k + 1 : ℕ) : ℂ) * π - (2 * k + 2) * θ := by
    push_cast
    ring
  rw [harg, cos_antiperiodic.nat_mul_sub_eq, cos_neg]

/-- The odd part of DLMF 10.35.3: for all complex `z` and `θ`,
`sinh(z sin θ) = 2 ∑_{k ≥ 0} (−1)ᵏ sin (2k + 1)θ I_{2k+1}(z)`. -/
theorem hasSum_neg_one_pow_mul_sin_mul_besselI_odd (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * sin ((2 * k + 1) * θ) * besselI (2 * k + 1) z))
      (sinh (z * sin θ)) := by
  have h := hasSum_cos_mul_besselI_odd z (π / 2 - θ)
  rw [cos_pi_div_two_sub] at h
  refine h.congr_fun fun k => ?_
  -- `(2k + 1)(π/2 - θ) = (π/2 - (2k + 1)θ) + kπ`, and `cos` is `π`-antiperiodic.
  have harg : (2 * k + 1) * (π / 2 - θ) = π / 2 - (2 * k + 1) * θ + (k : ℂ) * π := by ring
  rw [harg, cos_antiperiodic.add_nat_mul_eq, cos_pi_div_two_sub]

/-- DLMF 10.35.3: for all complex `z` and `θ`,
`e^{z sin θ} = I₀(z) + 2 ∑_{k ≥ 0} (−1)ᵏ sin (2k + 1)θ I_{2k+1}(z)
  + 2 ∑_{k ≥ 1} (−1)ᵏ cos 2kθ I_{2k}(z)`, here with the two series added term by term. -/
theorem hasSum_neg_one_pow_mul_sin_add_cos_mul_besselI (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * sin ((2 * k + 1) * θ) * besselI (2 * k + 1) z) +
        2 * ((-1) ^ (k + 1) * cos ((2 * k + 2) * θ) * besselI (2 * k + 2) z))
      (exp (z * sin θ) - besselI 0 z) := by
  have h := (hasSum_neg_one_pow_mul_sin_mul_besselI_odd z θ).add
    (hasSum_neg_one_pow_mul_cos_mul_besselI_even z θ)
  rwa [← add_sub_assoc, sinh_add_cosh] at h

/-- DLMF 10.35.4: `1 = I₀(z) − 2 I₂(z) + 2 I₄(z) − ⋯` for every complex `z`. -/
theorem hasSum_neg_one_pow_mul_besselI_even (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * besselI (2 * k + 2) z)) (1 - besselI 0 z) := by
  simpa using hasSum_neg_one_pow_mul_cos_mul_besselI_even z 0

/-- DLMF 10.35.5 with the upper signs: `e^z = I₀(z) + 2 I₁(z) + 2 I₂(z) + ⋯` for every complex
`z`. -/
theorem hasSum_besselI_succ (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (k + 1) z) (exp z - besselI 0 z) := by
  simpa using hasSum_cos_mul_besselI z 0

/-- DLMF 10.35.5 with the lower signs: `e^{−z} = I₀(z) − 2 I₁(z) + 2 I₂(z) − ⋯` for every
complex `z`. -/
theorem hasSum_neg_one_pow_mul_besselI_succ (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * besselI (k + 1) z)) (exp (-z) - besselI 0 z) := by
  have h := hasSum_cos_mul_besselI z π
  rw [cos_pi, mul_neg_one] at h
  refine h.congr_fun fun k => ?_
  have hk : ((k : ℂ) + 1) * π = 0 + ((k + 1 : ℕ) : ℂ) * π := by push_cast; ring
  rw [hk, cos_antiperiodic.add_nat_mul_eq, cos_zero, mul_one]

/-- DLMF 10.35.6, first series: `cosh z = I₀(z) + 2 I₂(z) + 2 I₄(z) + ⋯` for every complex
`z`. -/
theorem hasSum_besselI_even (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (2 * k + 2) z) (cosh z - besselI 0 z) := by
  simpa using hasSum_cos_mul_besselI_even z 0

/-- DLMF 10.35.6, second series: `sinh z = 2 I₁(z) + 2 I₃(z) + 2 I₅(z) + ⋯` for every complex
`z`. -/
theorem hasSum_besselI_odd (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (2 * k + 1) z) (sinh z) := by
  simpa using hasSum_cos_mul_besselI_odd z 0

end Complex
