/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Polynomial.Cyclotomic.Resultant

/-!
# Resultants of cyclotomic polynomials: examples

Over `ℤ`, `|Res(Φ₁₂, Φ₃)| = 2 ^ φ(3) = 4`, although the ideal `(Φ₃, Φ₁₂)` contains `2`, and
`|Res(Φ₉, Φ₃)| = 3 ^ φ(3) = 9`, although the ideal `(Φ₃, Φ₉)` contains `3`. So the resultant is
not the smallest positive integer in the ideal. The ratio `6` of the orders `6` and `1` is not a
prime power, so `Φ₆` and `Φ₁` have resultant `± 1`. Against the order `1` the resultant is, up to
sign, the value at one: `|Res(Φ₈, Φ₁)| = Φ₈(1) = 2`. Equal positive orders have resultant `0`.
-/

open Polynomial

namespace TauCeti.Examples

/-- `|Res(Φ₁₂, Φ₃)| = 2 ^ φ(3) = 4`. -/
example : ((cyclotomic 12 ℤ).resultant (cyclotomic 3 ℤ)).natAbs = 4 := by
  have h := Nat.natAbs_resultant_cyclotomic (3 * 2 ^ 2) 3
  rw [cycloAdjIndex_mul_prime_pow_self three_ne_zero Nat.prime_two two_ne_zero,
    Nat.gcd_eq_right (dvd_mul_right 3 _), Nat.totient_prime Nat.prime_three] at h
  simpa using h

/-- `|Res(Φ₉, Φ₃)| = 3 ^ φ(3) = 9`. -/
example : ((cyclotomic 9 ℤ).resultant (cyclotomic 3 ℤ)).natAbs = 9 := by
  have h := Nat.natAbs_resultant_cyclotomic (3 * 3 ^ 1) 3
  rw [cycloAdjIndex_mul_prime_pow_self three_ne_zero Nat.prime_three one_ne_zero,
    Nat.gcd_eq_right (dvd_mul_right 3 _), Nat.totient_prime Nat.prime_three] at h
  simpa using h

/-- The orders `6` and `1` have adjacency index `1`, so `|Res(Φ₆, Φ₁)| = 1`. -/
example : ((cyclotomic 6 ℤ).resultant (cyclotomic 1 ℤ)).natAbs = 1 := by
  have h6 : ¬IsPrimePow 6 := by decide
  rw [Nat.natAbs_resultant_cyclotomic, cycloAdjIndex_comm, cycloAdjIndex_one_left]
  simp [h6]

/-- `|Res(Φ₈, Φ₁)| = 2 ^ φ(1) = Φ₈(1) = 2`. -/
example : ((cyclotomic 8 ℤ).resultant (cyclotomic 1 ℤ)).natAbs = 2 := by
  have h := Nat.natAbs_resultant_cyclotomic (1 * 2 ^ 3) 1
  rw [cycloAdjIndex_mul_prime_pow_self one_ne_zero Nat.prime_two three_ne_zero,
    Nat.gcd_eq_right (dvd_mul_right 1 _), Nat.totient_one] at h
  simpa using h

/-- Equal positive orders have resultant `0`. -/
example : (cyclotomic 5 ℤ).resultant (cyclotomic 5 ℤ) = 0 := by
  rw [← Int.natAbs_eq_zero, Nat.natAbs_resultant_cyclotomic, cycloAdjIndex_self,
    zero_pow (Nat.totient_pos.2 (by norm_num)).ne']

end TauCeti.Examples
