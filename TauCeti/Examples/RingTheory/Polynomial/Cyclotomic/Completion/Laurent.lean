/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent

/-!
# Checks for the Laurent presentation of cyclotomic completions

These examples check that the polynomial and Laurent presentations of the cyclotomic completion
`ℤ[q]^S` agree. In the completion, the Laurent monomial `q` and the polynomial `q` have the same
image. Modulo `Φ_3`, the finite Laurent comparison sends the classes of the Laurent polynomials
`q` and `1 - q` to the classes of the polynomials `q` and `1 - q`.

When `S` contains one, the Laurent map followed by the Taylor expansion at the root one of `Φ_1`
sends `q⁻¹` to `∑ (-1) ^ n X ^ n`, `q + q⁻¹` to a series beginning `2 + X ^ 2`, and `q⁻²` to a
series beginning `1 - 2 X + 3 X ^ 2`.

The digits of `F q⁻¹`, for Kontsevich's element `F = ∑ P_n`, begin `1`, `2 q`, `3 q ^ 2`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.1, pp. 1141–1142.
-/

public section

open LaurentPolynomial Polynomial

namespace TauCeti.Examples

open CycloCompletion

variable {S : Set ℕ} (h1 : 1 ∈ S)

/-- The Laurent monomial `q` and the polynomial `q` have the same image in the cyclotomic
completion. -/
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
  have h := quotientSpanToLaurentAlgEquiv_mk_toLaurent
    (isUnit_coeff_zero_of_mem_cycloIndex (cyclotomic_mem_cycloIndex (Set.mem_singleton 3)))
    (1 - X : ℤ[X])
  rwa [map_sub toLaurent, map_one, toLaurent_X] at h

/-- At one, the Taylor expansion of `q⁻¹` is `1 - X + X ^ 2 - ⋯`. -/
example : taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-1))) =
    PowerSeries.mk fun n ↦ (-1) ^ n := by
  simp

/-- At one, `q + q⁻¹` has Taylor coefficients `2, 0, 1`. -/
example :
    PowerSeries.coeff 0 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T 1 + T (-1)))) = 2 ∧
      PowerSeries.coeff 1 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T 1 + T (-1)))) = 0 ∧
      PowerSeries.coeff 2 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T 1 + T (-1)))) = 1 := by
  simp [taylorAt_fromPoly, PowerSeries.coeff_X]

/-- At one, `q⁻²` has Taylor coefficients `1, -2, 3`. -/
example :
    PowerSeries.coeff 0 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-2)))) = 1 ∧
      PowerSeries.coeff 1 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-2)))) = -2 ∧
      PowerSeries.coeff 2 (taylorAt h1 (1 : ℤ) (by simp) (fromLaurent ℤ S (T (-2)))) = 3 := by
  have h : (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by simp [T_pow]
  rw [h, map_pow, map_pow]
  simp [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

/-- The first three factorial digits of `F q⁻¹` are `1`, `2 q` and `3 q ^ 2`. -/
example :
    letI x := kontsevich ℤ * (↑(unitX ℤ {n | 0 < n})⁻¹ : CycloCompletion ℤ {n | 0 < n})
    x.factorialDigit 0 = 1 ∧ x.factorialDigit 1 = 2 * X ∧ x.factorialDigit 2 = 3 * X ^ 2 := by
  norm_num

end TauCeti.Examples
