/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Congruence

/-!
# Congruence series of the formal Nahm series in rank one

* For `m = 2` and `k = 1` the series `H = t F_{A,2,1}` starts `t + 0 t ^ 2 + ⋯`, and the operator
  `(1 - σ) (1 - q⁻¹ σ)` of its equation kills the initial term, because `1 - q⁻¹ q = 0`.
* For `A = 1` the equation of order `3` has the factor `-q ^ 6` on the right, and the equation of
  order `2` the factor `q ^ 3`. So the sign depends on the parity of `m`.

## Main results

* `TauCeti.Examples.coeff_one_X_mul_congruenceNahmSeries_two`,
  `TauCeti.Examples.coeff_two_X_mul_congruenceNahmSeries_two`: the first coefficients for `m = 2`
  and `k = 1`.
* `TauCeti.Examples.aeval_torusScaleAlgHom_qPochhammer_two_X_eq_zero`: the operator of order `2`
  kills `t`.
* `TauCeti.Examples.aeval_torusScaleAlgHom_congruenceNahmSeries_one_three`,
  `TauCeti.Examples.aeval_torusScaleAlgHom_congruenceNahmSeries_one_two`: the equations for `A = 1`
  and `k = 0` of the orders `3` and `2`.
-/

public section

open Finsupp Matrix MvPowerSeries

namespace TauCeti.Examples

variable {R : Type*} [CommRing R]

/-- For `m = 2` and `k = 1` the restored series `t F_{A,2,1}` has the coefficient `1` at `t`. -/
theorem coeff_one_X_mul_congruenceNahmSeries_two (A : Matrix (Fin 1) (Fin 1) ℤ) (q : Rˣ) :
    coeff (single 0 1) (X 0 * congruenceNahmSeries A q 2 (single 0 1)) = 1 := by
  simpa [X_def] using
    coeff_add_monomial_mul (single 0 1) 0 (congruenceNahmSeries A q 2 (single 0 1)) (1 : R)

/-- For `m = 2` and `k = 1` the restored series `t F_{A,2,1}` has no term `t ^ 2`. -/
theorem coeff_two_X_mul_congruenceNahmSeries_two (A : Matrix (Fin 1) (Fin 1) ℤ) (q : Rˣ) :
    coeff (single 0 2) (X 0 * congruenceNahmSeries A q 2 (single 0 1)) = 0 := by
  have h : (single 0 2 : Fin 1 →₀ ℕ) = single 0 1 + single 0 1 := by rw [← Finsupp.single_add]
  rw [h, X_def, coeff_add_monomial_mul,
    coeff_congruenceNahmSeries_of_not_dvd (i := 0) A q _ (by simp), mul_zero]

/-- The operator `(1 - σ) (1 - q⁻¹ σ)` of order `2` kills the initial term `t` for `k = 1`. -/
theorem aeval_torusScaleAlgHom_qPochhammer_two_X_eq_zero (q : Rˣ) :
    Polynomial.aeval (torusScaleAlgHom q (Pi.single 0 1)).toLinearMap
      (qPochhammer Polynomial.X (Polynomial.C (↑q⁻¹ : R)) 2) (X 0 : MvPowerSeries (Fin 1) R) =
        0 := by
  ext n
  rw [coeff_aeval_torusScaleAlgHom_single, coeff_X]
  split_ifs with h
  · subst h
    simp [qPochhammer_succ]
  · simp

/-- For `A = 1` and `k = 0` the equation of order `3` has the factor `-q ^ 6`. -/
theorem aeval_torusScaleAlgHom_congruenceNahmSeries_one_three {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) :
    Polynomial.aeval (torusScaleAlgHom q (Pi.single 0 1)).toLinearMap
        (qPochhammer Polynomial.X (Polynomial.C (↑q⁻¹ : R)) 3)
        (congruenceNahmSeries (1 : Matrix (Fin 1) (Fin 1) ℤ) q 3 0) =
      C (-(q : R) ^ 6) * X 0 ^ 3 * torusScale q (Pi.single 0 3)
        (congruenceNahmSeries (1 : Matrix (Fin 1) (Fin 1) ℤ) q 3 0) := by
  have h := aeval_torusScaleAlgHom_monomial_mul_congruenceNahmSeries (R := R)
    (isSymm_one (n := Fin 1) (α := ℤ)) hq (m := 3) (k := 0) (j := 0) (by simp)
  have hcol : 3 • (1 : Matrix (Fin 1) (Fin 1) ℤ).col 0 = Pi.single 0 3 := by decide
  rw [hcol, monomial_zero_one, one_mul] at h
  rw [h]
  simp [Odd.neg_one_pow (n := 3) (by decide)]

/-- For `A = 1` and `k = 0` the equation of order `2` has the factor `q ^ 3`. -/
theorem aeval_torusScaleAlgHom_congruenceNahmSeries_one_two {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) :
    Polynomial.aeval (torusScaleAlgHom q (Pi.single 0 1)).toLinearMap
        (qPochhammer Polynomial.X (Polynomial.C (↑q⁻¹ : R)) 2)
        (congruenceNahmSeries (1 : Matrix (Fin 1) (Fin 1) ℤ) q 2 0) =
      C ((q : R) ^ 3) * X 0 ^ 2 * torusScale q (Pi.single 0 2)
        (congruenceNahmSeries (1 : Matrix (Fin 1) (Fin 1) ℤ) q 2 0) := by
  have h := aeval_torusScaleAlgHom_monomial_mul_congruenceNahmSeries (R := R)
    (isSymm_one (n := Fin 1) (α := ℤ)) hq (m := 2) (k := 0) (j := 0) (by simp)
  have hcol : 2 • (1 : Matrix (Fin 1) (Fin 1) ℤ).col 0 = Pi.single 0 2 := by decide
  rw [hcol, monomial_zero_one, one_mul] at h
  rw [h]
  simp

end TauCeti.Examples
