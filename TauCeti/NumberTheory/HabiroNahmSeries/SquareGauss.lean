/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# The square Gauss family

For `m > 0` let `ζ = exp (2πi/m)`. The normalized square of the quadratic Gauss sum,

`a'_m = (i/m) (∑_{k mod m} ζ^(k²))²`,

is a Gaussian integer which depends only on `m` modulo `4`: it is `-2`, `i`, `0`, `-i` for
`m ≡ 0, 1, 2, 3`. Equivalently `2 a'_m = -(1 + (-i)^m)²`.

For an odd number `p`, the value `a'_(pm)` is `a'_m` if `p ≡ 1 (mod 4)`, and the conjugate of `a'_m`
if `p ≡ 3 (mod 4)`. For an odd prime `p`, these are the scalar identities to which the gluing
equations of the Habiro ring over `ℤ[i, 1/2]` reduce for a family of constant power series. This
file proves only the identities in `ℤ[i]`. It does not treat the Habiro ring.

The source prints the value `½ (1 + i^m)²`. It agrees with `a'_m` if `4 ∤ m`, but it is `2` and not
`-2` if `4 ∣ m`.

## Main definitions

* `TauCeti.squareGaussTaylor m`: the Gaussian integer `a'_m`. In the source it is the value of the
  family at `exp (2πi/m)`.

## Main results

* `TauCeti.squareGaussTaylor_eq_gaussSum`: `a'_m` is `i/m` times the square of the Gauss sum.
* `TauCeti.two_mul_squareGaussTaylor`: the closed form `2 a'_m = -(1 + (-i)^m)²`.
* `TauCeti.squareGaussTaylor_of_four_dvd`, `TauCeti.squareGaussTaylor_of_mod_four_eq_one`,
  `TauCeti.squareGaussTaylor_of_mod_four_eq_two`, `TauCeti.squareGaussTaylor_of_mod_four_eq_three`:
  the four values.
* `TauCeti.squareGaussTaylor_mul_of_mod_four_eq_one`,
  `TauCeti.squareGaussTaylor_mul_of_mod_four_eq_three`: multiplication of the order by an odd
  number.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, Example 4.4, equation (290).
-/

public section

open Finset

namespace TauCeti

/-- The *square Gauss family*: the Gaussian integer `a'_m` is `-2`, `i`, `0`, `-i` for
`m ≡ 0, 1, 2, 3 (mod 4)`. For `m > 0` it is `i/m` times the square of the quadratic Gauss sum
`∑_{k mod m} exp (2πi k²/m)` (`TauCeti.squareGaussTaylor_eq_gaussSum`). -/
def squareGaussTaylor (m : ℕ) : GaussianInt :=
  if m % 4 = 0 then -2 else if m % 4 = 1 then ⟨0, 1⟩ else if m % 4 = 2 then 0 else ⟨0, -1⟩

/-- The value is `a'_m = -2` if `4 ∣ m`. -/
@[simp]
theorem squareGaussTaylor_of_four_dvd {m : ℕ} (h : 4 ∣ m) : squareGaussTaylor m = -2 := by
  simp [squareGaussTaylor, Nat.mod_eq_zero_of_dvd h]

/-- The value is `a'_m = i` if `m ≡ 1 (mod 4)`. -/
@[simp]
theorem squareGaussTaylor_of_mod_four_eq_one {m : ℕ} (h : m % 4 = 1) :
    squareGaussTaylor m = ⟨0, 1⟩ := by
  simp [squareGaussTaylor, h]

/-- The value is `a'_m = 0` if `m ≡ 2 (mod 4)`. -/
@[simp]
theorem squareGaussTaylor_of_mod_four_eq_two {m : ℕ} (h : m % 4 = 2) :
    squareGaussTaylor m = 0 := by
  simp [squareGaussTaylor, h]

/-- The value is `a'_m = -i` if `m ≡ 3 (mod 4)`. -/
@[simp]
theorem squareGaussTaylor_of_mod_four_eq_three {m : ℕ} (h : m % 4 = 3) :
    squareGaussTaylor m = ⟨0, -1⟩ := by
  simp [squareGaussTaylor, h]

/-- **Closed form.** `2 a'_m = -(1 + (-i)^m)²` for every `m`. -/
theorem two_mul_squareGaussTaylor (m : ℕ) :
    2 * squareGaussTaylor m = -(1 + (⟨0, -1⟩ : GaussianInt) ^ m) ^ 2 := by
  have h4 : (⟨0, -1⟩ : GaussianInt) ^ 4 = 1 := by ext <;> simp [pow_succ]
  have hm : (⟨0, -1⟩ : GaussianInt) ^ m = ⟨0, -1⟩ ^ (m % 4) := pow_eq_pow_mod m h4
  have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  rw [hm, squareGaussTaylor]
  interval_cases m % 4 <;> ext <;> simp [pow_succ]

/-- If `p ≡ 1 (mod 4)`, then `a'_(pm) = a'_m`. -/
@[simp]
theorem squareGaussTaylor_mul_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) (m : ℕ) :
    squareGaussTaylor (p * m) = squareGaussTaylor m := by
  simp [squareGaussTaylor, Nat.mul_mod, hp]

/-- If `p ≡ 3 (mod 4)`, then `a'_(pm)` is the conjugate of `a'_m`. -/
@[simp]
theorem squareGaussTaylor_mul_of_mod_four_eq_three {p : ℕ} (hp : p % 4 = 3) (m : ℕ) :
    squareGaussTaylor (p * m) = star (squareGaussTaylor m) := by
  have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  rw [squareGaussTaylor, squareGaussTaylor, Nat.mul_mod, hp]
  interval_cases m % 4 <;> ext <;> simp

/-- For `m > 0`, the Gaussian integer `a'_m` is `i/m` times the square of the Gauss sum
`∑_{k < m} exp (2πi k²/m)`. -/
theorem squareGaussTaylor_eq_gaussSum {m : ℕ} (hm : 0 < m) :
    (squareGaussTaylor m : ℂ) =
      Complex.I / m * (∑ k ∈ range m, Complex.exp (2 * Real.pi * Complex.I * k ^ 2 / m)) ^ 2 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hs : ((√(m : ℝ) : ℝ) : ℂ) ^ 2 = m := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  have hI : (1 + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
  have h2 : 2 * (squareGaussTaylor m : ℂ) = -(1 + (-Complex.I) ^ m) ^ 2 := by
    simpa [GaussianInt.toComplex_def', two_mul] using
      congrArg GaussianInt.toComplex (two_mul_squareGaussTaylor m)
  calc (squareGaussTaylor m : ℂ)
      = Complex.I * (1 + Complex.I) ^ 2 / 4 * (1 + (-Complex.I) ^ m) ^ 2 := by
        rw [hI]
        linear_combination h2 / 2 - (1 + (-Complex.I) ^ m) ^ 2 / 2 * Complex.I_sq
    _ = Complex.I * (1 + Complex.I) ^ 2 / 4 * (1 + (-Complex.I) ^ m) ^ 2 *
          (((√(m : ℝ) : ℝ) : ℂ) ^ 2 / m) := by
        rw [hs, div_self hm0, mul_one]
    _ = _ := by
        rw [sum_range_cexp_two_pi_I_sq_div]
        ring

end TauCeti
