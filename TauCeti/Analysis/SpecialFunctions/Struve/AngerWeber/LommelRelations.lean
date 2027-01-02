/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.Complex.IntegerCompl
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.Lommel.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series

/-!
# The Anger and Weber functions as Lommel functions

The Anger and Weber functions are combinations of the Lommel functions `s_{0,ν}` and `s_{−1,ν}`:

`𝐉_ν(z) = (sin πν / π) (s_{0,ν}(z) − ν s_{−1,ν}(z))`                       (DLMF 11.10.17),
`𝐄_ν(z) = −((1 + cos πν)/π) s_{0,ν}(z) − (ν/π)(1 − cos πν) s_{−1,ν}(z)`    (DLMF 11.10.18).

Both hold for every `z ∈ ℂ`, since the powers `z^{μ+1}` in `s_{0,ν}` and `s_{−1,ν}` are `z` and `1`.

DLMF states both for `ν ∉ ℤ`. The first needs this, because its right side vanishes at the
integers. The second holds at every order: `s_{0,ν}` is undefined at the odd integers, where
`1 + cos πν = 0`, and `s_{−1,ν}` at the even integers, where `ν (1 − cos πν) = 0`. So
`𝐄_n = −(2/π) s_{0,n}` for even `n` and `𝐄_n = −(2n/π) s_{−1,n}` for odd `n`.

## Main results

* `Complex.angerJ_eq_lommelSmallS`: the Anger function off the integers, DLMF 11.10.17.
* `Complex.weberE_eq_lommelSmallS`: the Weber function at every order, DLMF 11.10.18.

## Implementation notes

`s_{0,ν}` and `s_{−1,ν}` are multiples of the odd and the even series in the power series
`Complex.angerJ_eq_regularizedHGFun` and `Complex.weberE_eq_regularizedHGFun`. By Euler's reflection
formula the factors are `π / (2 cos (πν/2))` and `−π / (2ν sin (πν/2))`.

The proofs are adapted from `angerJ_lommel`, `weberE_lommel` and `lommel_Gamma_factors` in
`DLMF/Struve/AngerWeber/LommelSpecialValues.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), where the second formula is stated for
`ν ∉ ℤ`.

## References

* NIST *Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/11.10.vi>,
  11.10.17–11.10.18.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  Academic Press, 2007, 8.574.1–8.574.2, p. 955.
-/

public section

open scoped Real

namespace Complex

/-- `s_{0,ν}` as a multiple of the odd series of the Anger and Weber functions. At odd integers `ν`
both sides are `0`, by the values of `Γ` at its poles and of division by zero. -/
private theorem lommelSmallS_zero_left (ν z : ℂ) :
    lommelSmallS 0 ν z = π / (2 * cos (π * ν / 2)) *
      (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have hΓ : Gamma ((0 - ν + 1) / 2) * Gamma ((0 + ν + 1) / 2) = π / cos (π * ν / 2) := by
    have h := inv_Gamma_one_half_add_mul_inv_Gamma_one_half_sub (ν / 2)
    rw [← mul_inv, inv_eq_iff_eq_inv, inv_div, ← mul_div_assoc] at h
    rw [← h, mul_comm]
    ring_nf
  have h₁ : (0 - ν + 3) / 2 = 3 / 2 - ν / 2 := by ring
  have h₂ : (0 + ν + 3) / 2 = 3 / 2 + ν / 2 := by ring
  have h₃ : -(z / 2) ^ 2 = -z ^ 2 / 4 := by ring
  rw [lommelSmallS_def, mul_assoc (2 ^ _), hΓ, h₁, h₂, h₃, Multiset.pair_comm, zero_sub, zero_add,
    cpow_neg_one, cpow_one]
  ring

/-- `ν s_{−1,ν}` as a multiple of the even series of the Anger and Weber functions. At even integers
`ν` both sides are `0`, by the values of `Γ` at its poles and of division by zero. -/
private theorem mul_lommelSmallS_neg_one_left (ν z : ℂ) :
    ν * lommelSmallS (-1) ν z = -(π / (2 * sin (π * ν / 2))) *
      regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) := by
  have hΓ : ν * (Gamma ((-1 - ν + 1) / 2) * Gamma ((-1 + ν + 1) / 2)) =
      -(2 * π / sin (π * ν / 2)) := by
    obtain rfl | hν := eq_or_ne ν 0
    · simp
    have h := Gamma_mul_Gamma_one_sub (ν / 2)
    have ha := Gamma_add_one (-(ν / 2)) (neg_ne_zero.2 (div_ne_zero hν two_ne_zero))
    rw [neg_add_eq_sub] at ha
    rw [ha, ← mul_div_assoc] at h
    have h₁ : (-1 - ν + 1) / 2 = -(ν / 2) := by ring
    have h₂ : (-1 + ν + 1) / 2 = ν / 2 := by ring
    rw [h₁, h₂, mul_div_assoc, ← h]
    ring
  have h₁ : (-1 - ν + 3) / 2 = 1 - ν / 2 := by ring
  have h₂ : (-1 + ν + 3) / 2 = 1 + ν / 2 := by ring
  have h₃ : -(z / 2) ^ 2 = -z ^ 2 / 4 := by ring
  have h2 : (2 : ℂ) ^ (-1 - 1 : ℂ) = 1 / 4 := by
    rw [show (-1 - 1 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
    norm_num
  rw [lommelSmallS_def, h2, h₁, h₂, h₃, Multiset.pair_comm, neg_add_cancel, cpow_zero, mul_one,
    mul_assoc (1 / 4)]
  linear_combination
    (1 / 4 * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4)) * hΓ

/-- **The Anger function through Lommel functions** (DLMF 11.10.17): for `ν ∉ ℤ` and every `z`,
`𝐉_ν(z) = (sin πν / π) (s_{0,ν}(z) − ν s_{−1,ν}(z))`. -/
theorem angerJ_eq_lommelSmallS {ν : ℂ} (hν : ν ∈ integerComplement) (z : ℂ) :
    angerJ ν z = sin (π * ν) / π * (lommelSmallS 0 ν z - ν * lommelSmallS (-1) ν z) := by
  have hsin : sin (π * ν) = 2 * sin (π * ν / 2) * cos (π * ν / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have h := sin_pi_mul_ne_zero hν
  rw [hsin] at h
  have hs : sin (π * ν / 2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hc : cos (π * ν / 2) ≠ 0 := right_ne_zero_of_mul h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [angerJ_eq_regularizedHGFun, lommelSmallS_zero_left, mul_lommelSmallS_neg_one_left, hsin]
  field_simp
  ring

/-- **The Weber function through Lommel functions** (DLMF 11.10.18): for every `ν` and `z`,
`𝐄_ν(z) = −((1 + cos πν)/π) s_{0,ν}(z) − (ν/π)(1 − cos πν) s_{−1,ν}(z)`. DLMF assumes `ν ∉ ℤ`; at
an integer order the term with the undefined Lommel function has the coefficient `0`. -/
theorem weberE_eq_lommelSmallS (ν z : ℂ) :
    weberE ν z = -((1 + cos (π * ν)) / π) * lommelSmallS 0 ν z -
      ν / π * (1 - cos (π * ν)) * lommelSmallS (-1) ν z := by
  have hcos : cos (π * ν) = 2 * cos (π * ν / 2) ^ 2 - 1 := by
    rw [← cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hcos' : 1 - cos (π * ν) = 2 * sin (π * ν / 2) ^ 2 := by
    rw [hcos, cos_sq']
    ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- valid also where the sine or the cosine vanishes
  have hdiv (a : ℂ) : 2 * a ^ 2 / π * (π / (2 * a)) = a := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    · field_simp
  have hrw : ν / π * (1 - cos (π * ν)) * lommelSmallS (-1) ν z =
      (1 - cos (π * ν)) / π * (ν * lommelSmallS (-1) ν z) := by ring
  rw [hrw, hcos', hcos, weberE_eq_regularizedHGFun, lommelSmallS_zero_left,
    mul_lommelSmallS_neg_one_left]
  linear_combination
    -regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) * hdiv (sin (π * ν / 2)) +
      z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4) *
        hdiv (cos (π * ν / 2))

end Complex
