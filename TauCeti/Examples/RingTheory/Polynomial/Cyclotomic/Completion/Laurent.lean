/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Taylor expansions of Laurent polynomials at one

Let `S` be a set of orders containing one. The Laurent-polynomial map `ℤ[q, q⁻¹] → ℤ[q]^S`,
followed by the Taylor expansion at the root one of `Φ_1`, sends `q⁻¹` to `∑ (-1) ^ n X ^ n`,
`q + q⁻¹` to a series beginning `2 + X ^ 2`, and `q⁻²` to a series beginning
`1 - 2 X + 3 X ^ 2`.
-/

public section

open LaurentPolynomial Polynomial

namespace TauCeti.Examples

open CycloCompletion

variable {S : Set ℕ} (h1 : 1 ∈ S)

/-- The Laurent map sends the Laurent monomial `q` to the polynomial `q`. -/
example : fromLaurent ℤ S (T 1) = fromPoly ℤ S X := by
  simp

/-- The finite Laurent comparison modulo `Φ_3` sends the Laurent monomial `q` to the class
of `q`. -/
example : quotientSpanToLaurentAlgEquiv
    (isUnit_coeff_zero_of_mem_cycloIndex (cyclotomic_mem_cycloIndex (Set.mem_singleton 3)))
    (Ideal.Quotient.mk _ (T 1)) = AdjoinRoot.mk (cyclotomic 3 ℤ) X := by
  rw [← toLaurent_X, quotientSpanToLaurentAlgEquiv_mk_toLaurent]

/-- The finite Laurent comparison modulo `Φ_3` sends `1 - q` to the class of `1 - q`. -/
example : quotientSpanToLaurentAlgEquiv
    (isUnit_coeff_zero_of_mem_cycloIndex (cyclotomic_mem_cycloIndex (Set.mem_singleton 3)))
    (Ideal.Quotient.mk _ (1 - T 1)) = AdjoinRoot.mk (cyclotomic 3 ℤ) (1 - X) := by
  rw [← toLaurent_X, ← map_one toLaurent, ← map_sub, quotientSpanToLaurentAlgEquiv_mk_toLaurent]

/-- At one, the Taylor expansion of `q⁻¹` is `1 - X + X ^ 2 - ⋯`. -/
theorem taylorAt_one_fromLaurent_T_neg_one :
    taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-1))) =
      PowerSeries.mk fun n ↦ (-1) ^ n := by
  have hq : taylorAt h1 (1 : ℤ) (by simp) (fromPoly ℤ S X) = 1 + PowerSeries.X := by
    simp [taylorAt_fromPoly, add_comm]
  have hinv : taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-1))) *
      (1 + PowerSeries.X) = 1 := by
    rw [← hq, ← map_mul, fromLaurent_T, zpow_neg_one, val_inv_unitX_mul_fromPoly_X, map_one]
  have hgeom : (1 + PowerSeries.X) * (PowerSeries.mk fun n ↦ (-1 : ℤ) ^ n) = 1 := by
    simpa [PowerSeries.rescale_mk, sub_eq_add_neg, mul_comm] using
      congrArg (PowerSeries.rescale (-1 : ℤ)) (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℤ))
  exact left_inv_eq_right_inv hinv hgeom

/-- At one, `q + q⁻¹` has Taylor coefficients `2, 0, 1`. -/
example :
    PowerSeries.coeff 0 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T 1 + T (-1)))) = 2 ∧
      PowerSeries.coeff 1 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T 1 + T (-1)))) = 0 ∧
      PowerSeries.coeff 2 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T 1 + T (-1)))) = 1 := by
  rw [map_add, map_add, taylorAt_one_fromLaurent_T_neg_one]
  simp [taylorAt_fromPoly, PowerSeries.coeff_X]

/-- At one, `q⁻²` has Taylor coefficients `1, -2, 3`. -/
example :
    PowerSeries.coeff 0 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-2)))) = 1 ∧
      PowerSeries.coeff 1 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-2)))) = -2 ∧
      PowerSeries.coeff 2 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-2)))) = 3 := by
  have h : (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by simp [T_pow]
  rw [h, map_pow, map_pow, taylorAt_one_fromLaurent_T_neg_one]
  simp [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

end TauCeti.Examples
