/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial.Taylor

/-!
# Factorial polynomials at `q = z_m (1 - u)`: reference values

In every order `m`, the polynomial Taylor expansion sends `q`, `q ^ 2` and `1 - q` to
`z_m (1 - u)`, `z_m ^ 2 (1 - 2u + u ^ 2)` and `1 - z_m + z_m u`. The leading Taylor factor has
`D_{1,4} = 3! = 6`, `D_{m,1} = m` and `D_{2,2} = 8`; the last fixes the sign of `q = z (1 - u)`,
the exponent `2 l - 1` and both complete blocks of nonmultiples. So `P_3(z_2 (1 - u))` has
coefficient `8` at `u`, `P_5(z_2 (1 - u)) ≡ 64 u ^ 2 (mod u ^ 3)`, and `P_3(1 - u)` is divisible
by `u ^ 3`. The product `∏_{k = 1}^{m - 1} (1 - z_m ^ k) = m` is empty at `m = 1`, it is
`1 - z_2 = 2` at `m = 2`, and `(1 - z_3) (1 - z_3 ^ 2) = 3` at `m = 3`.
-/

public section

open Polynomial TauCeti

namespace TauCeti.Examples

/-- In every order `m`, `q` expands as `z_m (1 - u)`. -/
example (m : ℕ) : polyTaylor ℤ m X = C (AdjoinRoot.root (cyclotomic m ℤ)) * (1 - X) :=
  polyTaylor_X ℤ m

/-- In every order `m`, `q ^ 2` expands as `z_m ^ 2 (1 - 2u + u ^ 2)`. -/
example (m : ℕ) : polyTaylor ℤ m (X ^ 2) =
    C (AdjoinRoot.root (cyclotomic m ℤ) ^ 2) * (1 - 2 * X + X ^ 2) := by
  rw [map_pow, polyTaylor_X, mul_pow, C_pow]
  ring

/-- In every order `m`, `1 - q` expands as `1 - z_m + z_m u`. -/
example (m : ℕ) : polyTaylor ℤ m (1 - X) =
    1 - C (AdjoinRoot.root (cyclotomic m ℤ)) + C (AdjoinRoot.root (cyclotomic m ℤ)) * X := by
  rw [map_sub, map_one, polyTaylor_X]
  ring

/-- `D_{1,4} = 3! = 6`. -/
example : leadingTaylorFactor 1 4 = 6 := by
  norm_num [leadingTaylorFactor_def]

/-- `D_{m,1} = m` for every `m`. -/
example (m : ℕ) : leadingTaylorFactor m 1 = m :=
  leadingTaylorFactor_one m

/-- `D_{2,2} = 8`. -/
example : leadingTaylorFactor 2 2 = 8 := by
  norm_num [leadingTaylorFactor_def]

/-- The coefficient of `u` in `P_3(z_2 (1 - u))` is `D_{2,2} = 8`. -/
example : (polyTaylor ℤ 2 (factorialPoly ℤ 3)).coeff 1 = 8 := by
  have h : leadingTaylorFactor 2 2 = 8 := by norm_num [leadingTaylorFactor_def]
  simpa [h] using coeff_polyTaylor_factorialPoly_mul_sub_one (R := ℤ) 2 2

/-- `P_3(1 - u)` is divisible by `u ^ 3`. -/
example : X ^ 3 ∣ polyTaylor ℤ 1 (factorialPoly ℤ 3) := by
  simpa using X_pow_div_dvd_polyTaylor_factorialPoly (R := ℤ) (m := 1) 3

/-- `P_5(z_2 (1 - u)) ≡ D_{2,3} u ^ 2 = 64 u ^ 2 (mod u ^ 3)`. -/
example : X ^ 3 ∣ polyTaylor ℤ 2 (factorialPoly ℤ 5) - 64 * X ^ 2 := by
  have h : leadingTaylorFactor 2 3 = 64 := by norm_num [leadingTaylorFactor_def]
  simpa [h] using X_pow_dvd_polyTaylor_factorialPoly_sub_leadingTaylorFactor_mul (R := ℤ) 2 3

/-- At order one the product `∏_{k = 1}^{0} (1 - z_1 ^ k)` is empty, and its value is one. -/
example : ∏ k ∈ Finset.range (1 - 1), (1 - AdjoinRoot.root (cyclotomic 1 ℤ) ^ (k + 1)) = 1 :=
  (prod_one_sub_root_adjoinRoot_cyclotomic_pow ℤ 1).trans Nat.cast_one

/-- At order two, `1 - z_2 = 2`: the root of `Φ_2 = q + 1` is `-1`. -/
example : 1 - AdjoinRoot.root (cyclotomic 2 ℤ) = 2 := by
  simpa using prod_one_sub_root_adjoinRoot_cyclotomic_pow ℤ 2

/-- At order three, `(1 - z_3) (1 - z_3 ^ 2) = 3`. -/
example :
    (1 - AdjoinRoot.root (cyclotomic 3 ℤ)) * (1 - AdjoinRoot.root (cyclotomic 3 ℤ) ^ 2) = 3 := by
  simpa [Finset.prod_range_succ] using prod_one_sub_root_adjoinRoot_cyclotomic_pow ℤ 3

end TauCeti.Examples
