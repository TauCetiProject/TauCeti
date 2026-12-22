/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.NumberTheory.Bernoulli.Function

/-!
# The shifted Euler–Maclaurin formula for monomials

For one sample at offset `θ` in `[0, 1]`, the shifted Euler–Maclaurin formula of a monomial `x ^ n`
expresses `θ ^ n` through values of Bernoulli polynomials and a remainder integral. At `θ = 1/4`
the remainder is `3/64` for `x ^ 3` at order two and `7/3840` for `x ^ 4` at order three. Both are
nonzero, so they fix the sign `(-1) ^ (k + 1)` of the remainder for an even and for an odd order.

## Main results

* `TauCeti.Examples.pow_eq_eulerMaclaurin`: the formula of order `k` for `x ^ n` on `[0, 1]`.
* `TauCeti.Examples.eulerMaclaurin_remainder_cube` and
  `TauCeti.Examples.eulerMaclaurin_remainder_pow_four`: the two remainders.
-/

public section

open Finset
open scoped Nat

namespace TauCeti.Examples

/-- The shifted Euler–Maclaurin formula of order `k ≥ 1` for `x ^ n` and one sample `θ ∈ [0, 1]`. -/
theorem pow_eq_eulerMaclaurin (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    θ ^ n = (∫ x in (0 : ℝ)..1, x ^ n) + ∑ s ∈ Icc 1 k, bernoulliFun s θ / s ! *
        (n.descFactorial (s - 1) * 1 ^ (n - (s - 1)) -
          n.descFactorial (s - 1) * 0 ^ (n - (s - 1))) +
      (-1) ^ (k + 1) / k ! * ∫ x in (0 : ℝ)..1,
        bernoulliFun k (Int.fract (x - θ)) * (n.descFactorial k * x ^ (n - k)) := by
  have h := sum_range_add_eq_eulerMaclaurin_of_hasDerivAt (E := ℝ) (a := 0) (M := 1)
    (g := fun i x ↦ n.descFactorial i * x ^ (n - i)) hθ hk (fun i _ ↦ by fun_prop)
    (fun i _ x _ ↦ by
      refine ((hasDerivAt_pow (n - i) x).const_mul _).congr_deriv ?_
      rw [Nat.descFactorial_succ, Nat.sub_sub]
      push_cast
      ring)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  simpa only [sum_range_one, Nat.descFactorial_zero, Nat.cast_zero, Nat.cast_one, Nat.sub_zero,
    one_mul, zero_add, smul_eq_mul] using h

/-- At order two and offset `1/4`, the remainder for `x ^ 3` is `3/64`. -/
theorem eulerMaclaurin_remainder_cube :
    (-1) ^ 3 / 2 ! * ∫ x in (0 : ℝ)..1, bernoulliFun 2 (Int.fract (x - 1 / 4)) * (6 * x) =
      (3 / 64 : ℝ) := by
  have h := pow_eq_eulerMaclaurin 3 (k := 2) (by norm_num) (θ := 1 / 4) (by norm_num)
  norm_num [sum_Icc_succ_top, Nat.descFactorial, Nat.factorial] at h ⊢
  linarith

/-- At order three and offset `1/4`, the remainder for `x ^ 4` is `7/3840`. -/
theorem eulerMaclaurin_remainder_pow_four :
    (-1) ^ 4 / 3 ! * ∫ x in (0 : ℝ)..1, bernoulliFun 3 (Int.fract (x - 1 / 4)) * (24 * x) =
      (7 / 3840 : ℝ) := by
  have h := pow_eq_eulerMaclaurin 4 (k := 3) (by norm_num) (θ := 1 / 4) (by norm_num)
  norm_num [sum_Icc_succ_top, Nat.descFactorial, Nat.factorial] at h ⊢
  linarith

end TauCeti.Examples
