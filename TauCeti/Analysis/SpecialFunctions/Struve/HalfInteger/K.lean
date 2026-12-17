/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.KM
import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.Struve.HalfInteger.Basic

/-!
# The Struve functions `𝐊_{n+1/2}` and `𝐋_{n+1/2}` as finite sums

On the slit plane, at the positive half-odd orders, the Struve function of the second kind
`𝐊_ν = 𝐇_ν − Y_ν` and the difference `I_{−ν} − 𝐋_ν` are elementary (DLMF 11.4.1–11.4.2): for
`n : ℕ`,

`𝐊_{n+1/2}(z) = (2/(πz))^{1/2} ∑_{m=0}^{n} (2m)! / (2^{2m} m! (n−m)!) (z/2)^{n−2m}`,
`𝐋_{n+1/2}(z) = I_{−n−1/2}(z) −
  (2/(πz))^{1/2} ∑_{m=0}^{n} (−1)ᵐ (2m)! / (2^{2m} m! (n−m)!) (z/2)^{n−2m}`.

Both follow from the three-term recurrences in the order. As functions of the order `ν`, `𝐊_ν` and
`I_{−ν} − 𝐋_ν` satisfy the same inhomogeneous recurrence up to a sign `σ = ±1`, and both vanish at
`ν = −½`, where `𝐇_{−1/2} = Y_{−1/2}` and `𝐋_{−1/2} = I_{1/2}`. The finite sums satisfy the
recurrence with the same initial values.

## Main results

* `Complex.struveK_natCast_add_one_half`: DLMF 11.4.1.
* `Complex.struveL_natCast_add_one_half`: DLMF 11.4.2.

## References

* *NIST Digital Library of Mathematical Functions*, [§11.4(i)](https://dlmf.nist.gov/11.4.i),
  equations 11.4.1 and 11.4.2.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §3.10.3, p. 115.

The statements, and the use of one finite sum with a sign for the two functions, follow
`DLMF/Struve/HalfIntegerOrders.lean` (`struveK_nat_add_half`, `struveL_nat_add_half`,
`struveHalfCoeff_succ`) of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>). The
proofs here use the three-term recurrences in place of derivatives.
-/

public section

open Finset
open scoped Nat Real

namespace Complex

/-! ### The finite sums -/

/-- The finite Laurent sum of DLMF 11.4.1 (`σ = 1`) and DLMF 11.4.2 (`σ = −1`). -/
private noncomputable def halfOddSum (σ z : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), σ ^ m * ((2 * m)! / (2 ^ (2 * m) * m ! * (n - m)!)) *
    (z / 2) ^ ((n : ℤ) - 2 * m)

/-- Shifting both indices of the coefficient multiplies it by `(2m + 1)/2`. -/
private theorem halfOddCoeff_succ (n m : ℕ) :
    ((2 * (m + 1))! / (2 ^ (2 * (m + 1)) * (m + 1)! * (n + 1 - (m + 1))!) : ℂ) =
      (2 * m + 1) / 2 * ((2 * m)! / (2 ^ (2 * m) * m ! * (n - m)!)) := by
  have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  rw [Nat.add_sub_add_right, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The terms of index `m + 1` of the sum for `n + 1`, for `z ≠ 0`. -/
private theorem halfOddSum_succ (σ : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    halfOddSum σ z (n + 1) = (z / 2) ^ (n + 1) / (n + 1)! +
      σ / z * ∑ m ∈ range (n + 1), (2 * m + 1) *
        (σ ^ m * ((2 * m)! / (2 ^ (2 * m) * m ! * (n - m)!)) * (z / 2) ^ ((n : ℤ) - 2 * m)) := by
  rw [halfOddSum, sum_range_succ', add_comm, mul_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun m _ => ?_)
  · simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.cast_zero, sub_zero, zpow_natCast]
    ring
  · rw [halfOddCoeff_succ,
      show ((n + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = (n - 2 * m : ℤ) - 1 by push_cast; ring,
      zpow_sub_one₀ (div_ne_zero hz two_ne_zero), inv_div]
    ring

/-- The three-term recurrence in `n` of the finite sums. -/
private theorem halfOddSum_recurrence (σ : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    halfOddSum σ z (n + 2) = σ * ((2 * n + 3) / z * halfOddSum σ z (n + 1) - halfOddSum σ z n) +
      (z / 2) ^ (n + 2) / (n + 2)! := by
  -- The sum for `n` is the sum for `n + 1` with weights `(2/z) (n + 1 − m)`.
  have h : halfOddSum σ z n = 2 / z * ∑ m ∈ range (n + 2), ((n : ℂ) + 1 - m) *
      (σ ^ m * ((2 * m)! / (2 ^ (2 * m) * m ! * (n + 1 - m)!)) *
        (z / 2) ^ (((n + 1 : ℕ) : ℤ) - 2 * m)) := by
    have hlast : (n : ℂ) + 1 - ((n + 1 : ℕ) : ℂ) = 0 := by rw [Nat.cast_add_one, sub_self]
    rw [sum_range_succ _ (n + 1), hlast, zero_mul, add_zero, mul_sum, halfOddSum]
    refine sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have hne : (n : ℂ) + 1 - m ≠ 0 := by
      rw [← Nat.cast_add_one, ← Nat.cast_sub (by lia)]
      exact Nat.cast_ne_zero.2 (by lia)
    rw [Nat.succ_sub hmn, Nat.factorial_succ,
      show ((n + 1 : ℕ) : ℤ) - 2 * m = (n - 2 * m : ℤ) + 1 by push_cast; ring,
      zpow_add_one₀ (div_ne_zero hz two_ne_zero)]
    push_cast [hmn]
    rw [show (n : ℂ) - m + 1 = n + 1 - m by ring]
    field_simp
  rw [halfOddSum_succ σ hz, h, halfOddSum, add_comm]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  push_cast
  ring

/-- A sequence with the inhomogeneous recurrence of `𝐊_{n−1/2}` (`σ = 1`) or
`I_{−n+1/2} − 𝐋_{n−1/2}` (`σ = −1`) and initial value `0` is a multiple of the finite sums. -/
private theorem eq_mul_halfOddSum_of_recurrence {σ A z : ℂ} (hz : z ≠ 0) {u : ℕ → ℂ}
    (h0 : u 0 = 0)
    (hu : ∀ n : ℕ, u (n + 2) = σ * ((2 * n + 1) / z * u (n + 1) - u n) +
      A * ((z / 2) ^ (n + 1) / (n + 1)!)) (h1 : u 1 = A) (n : ℕ) :
    u (n + 1) = A * halfOddSum σ z n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h1, halfOddSum]
  | one =>
    rw [hu 0, h0, h1, halfOddSum_succ σ hz]
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_div, sub_zero, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one, range_one, zero_tsub, Nat.factorial_zero, mul_one,
      zero_sub, zpow_neg, sum_singleton, pow_zero, ne_eq, one_ne_zero, not_false_eq_true, div_self,
      zpow_ofNat, inv_one]
    ring
  | more n ih₀ ih₁ =>
    rw [hu (n + 1), ih₀, ih₁, halfOddSum_recurrence σ hz]
    push_cast
    ring

/-! ### The recurrences in the order -/

/-- The forcing term of the Struve recurrences at the order `n + ½`. -/
private theorem struve_forcing_natCast_add_one_half (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    (z / 2) ^ ((n : ℂ) + 1 / 2) / (√π * Gamma ((n : ℂ) + 1 / 2 + 3 / 2)) =
      (2 / (π * z)) ^ (1 / 2 : ℂ) * ((z / 2) ^ (n + 1) / (n + 1)!) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero hz) two_ne_zero
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hz2)
  have hs : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, pow_two] using cpow_ofNat_inv_pow (z / 2) 2
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hF : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [show (n : ℂ) + 1 / 2 + 3 / 2 = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, two_div_pi_mul_cpow_one_half (slitPlane_arg_ne_pi hz),
    cpow_add _ _ hz2, cpow_natCast, pow_succ, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hπ hF) (mul_ne_zero (mul_ne_zero hπ hq) hF)]
  linear_combination (z / 2) ^ n * (√π : ℂ) * ((n + 1)! : ℂ) * hs

/-- **DLMF 11.4.1**: for `n : ℕ` and `z` in the slit plane,
`𝐊_{n+1/2}(z) = (2/(πz))^{1/2} ∑_{m=0}^{n} (2m)! / (2^{2m} m! (n−m)!) (z/2)^{n−2m}`. -/
theorem struveK_natCast_add_one_half (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveK (n + 1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) *
      ∑ m ∈ range (n + 1), ((2 * m)! / (2 ^ (2 * m) * m ! * (n - m)!) : ℂ) *
        (z / 2) ^ ((n : ℤ) - 2 * m) := by
  have hz₀ := slitPlane_ne_zero hz
  have harg := slitPlane_arg_ne_pi hz
  have h := eq_mul_halfOddSum_of_recurrence (σ := 1) (A := (2 / (π * z)) ^ (1 / 2 : ℂ)) hz₀
    (u := fun n => struveK (n - 1 / 2) z) ?_ (fun n => ?_) ?_ n
  · simp only [halfOddSum, one_pow, one_mul] at h
    rw [← h]
    congr 1
    push_cast
    ring
  · simp only [Nat.cast_zero, zero_sub]
    rw [struveK_def, besselY_neg_one_half harg, ← neg_div, struveH_neg_one_half_eq_sin_div,
      two_div_pi_mul_cpow_one_half harg]
    ring
  · have hH := struveH_sub_one_add_struveH_add_one ((n : ℂ) + 1 / 2) hz
    have hY := besselY_sub_one_add_besselY_add_one ((n : ℂ) + 1 / 2) z
    rw [struve_forcing_natCast_add_one_half n hz] at hH
    simp only [struveK_def]
    push_cast
    rw [show (n : ℂ) + 2 - 1 / 2 = n + 1 / 2 + 1 by ring,
      show (n : ℂ) + 1 - 1 / 2 = n + 1 / 2 by ring, show (n : ℂ) - 1 / 2 = n + 1 / 2 - 1 by ring]
    linear_combination hH - hY
  · simp only [Nat.cast_one]
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, struveK_def, besselY_one_half harg,
      struveH_half hz]
    ring

/-- **DLMF 11.4.2**: for `n : ℕ` and `z` in the slit plane, `𝐋_{n+1/2}(z) = I_{−n−1/2}(z) −
(2/(πz))^{1/2} ∑_{m=0}^{n} (−1)ᵐ (2m)! / (2^{2m} m! (n−m)!) (z/2)^{n−2m}`. -/
theorem struveL_natCast_add_one_half (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (n + 1 / 2) z = besselI (-n - 1 / 2) z - (2 / (π * z)) ^ (1 / 2 : ℂ) *
      ∑ m ∈ range (n + 1), (-1) ^ m * ((2 * m)! / (2 ^ (2 * m) * m ! * (n - m)!) : ℂ) *
        (z / 2) ^ ((n : ℤ) - 2 * m) := by
  have hz₀ := slitPlane_ne_zero hz
  have harg := slitPlane_arg_ne_pi hz
  have h := eq_mul_halfOddSum_of_recurrence (σ := -1) (A := (2 / (π * z)) ^ (1 / 2 : ℂ)) hz₀
    (u := fun n => besselI (-(n - 1 / 2)) z - struveL (n - 1 / 2) z) ?_ (fun n => ?_) ?_ n
  · simp only [halfOddSum] at h
    rw [← h]
    push_cast
    rw [show (n : ℂ) + 1 - 1 / 2 = n + 1 / 2 by ring, neg_add']
    ring
  · have hL := struveL_neg_natCast_sub_one_half 0 z
    simp only [Nat.cast_zero, neg_zero, zero_add] at hL
    simp only [Nat.cast_zero]
    rw [hL, zero_sub, neg_neg, sub_self]
  · have hL := struveL_sub_one_sub_struveL_add_one ((n : ℂ) + 1 / 2) hz
    have hI := two_mul_self_mul_besselI (-((n : ℂ) + 1 / 2)) z
    rw [struve_forcing_natCast_add_one_half n hz] at hL
    push_cast
    rw [show (n : ℂ) + 2 - 1 / 2 = n + 1 / 2 + 1 by ring,
      show (n : ℂ) + 1 - 1 / 2 = n + 1 / 2 by ring, show (n : ℂ) - 1 / 2 = n + 1 / 2 - 1 by ring,
      neg_add' _ 1, neg_sub', sub_neg_eq_add]
    have hI' : besselI (-((n : ℂ) + 1 / 2) - 1) z = besselI (-((n : ℂ) + 1 / 2) + 1) z -
        (2 * n + 1) / z * besselI (-((n : ℂ) + 1 / 2)) z := by
      rw [eq_sub_iff_add_eq, ← mul_right_inj' hz₀, mul_add, ← mul_assoc, mul_div_cancel₀ _ hz₀]
      linear_combination -hI
    rw [hI']
    linear_combination hL
  · simp only [Nat.cast_one]
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, besselI_neg_one_half harg,
      struveL_one_half_eq_div, two_div_pi_mul_cpow_one_half harg]
    ring

end Complex
