/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Computational.PhiNewtonSide

/-!
# Checks for `φ`-Newton sides and residual polynomials

The checks of README 2.18 and 2.19 of the roadmap `ComputationalNumberTheory`, for `p = 3` and
`φ = X`. In base `X` the coefficients of `f` are the constants `C (f.coeff i)`
(`TauCeti.Computational.phiExpansion_X`).

* `X ^ 2 - 3` has the side `(s, u, e, h, d) = (0, 1, 2, 1, 1)` of slope `-1 / 2`, and no side of
  slope `-1`. Its residual polynomial is `Y - 1`.
* The zero polynomial has no side, and its residual polynomial is `0`.
* `(X - 3) ^ 2` has the side `(0, 2, 1, 1, 2)` of slope `-1` and the residual polynomial
  `(Y - 1) ^ 2`, which is not square-free.

## References

* J. Guàrdia, J. Montes and E. Nart, *Newton polygons of higher order in algebraic number
  theory*, arXiv:0807.2620v2, Definitions 1.6 to 1.9, pp. 7-8.
-/

open Polynomial TauCeti.Computational

-- README 2.18, computed value and non-example, and README 2.19, computed value:
-- `X ^ 2 - 3` has the `3`-adic side of slope `-1 / 2` from `(0, 1)` to `(2, 0)`, no side of
-- slope `-1`, and the residual polynomial `Y - 1` (not `Y` and not `Y ^ 2 - 1`) on its side.
example : IsPhiNewtonSide 3 X (X ^ 2 - 3) 0 1 2 1 1 ∧
    (∀ s u d, ¬IsPhiNewtonSide 3 X (X ^ 2 - 3) s u 1 1 d) ∧
    phiResidualPolynomial 3 X (X ^ 2 - 3) 0 1 2 1 1 = X - 1 := by
  have hC {c : ℤ} {N : ℕ} (h1 : (3 : ℤ) ^ N ∣ c) (h2 : ¬(3 : ℤ) ^ (N + 1) ∣ c) :
      coefficientValuation 3 (C c) = N := by
    refine (coefficientValuation_eq_iff (by norm_num)).2 ⟨fun i ↦ ?_, 0, by simpa using h2⟩
    rw [coeff_C]
    split_ifs
    · simpa using h1
    · exact dvd_zero _
  have hz {i : ℕ} (h0 : i ≠ 0) (h2 : i ≠ 2) : phiExpansion X (X ^ 2 - 3 : ℤ[X]) i = 0 := by
    simp [coeff_X_pow, h0, h2]
  have hv0 : coefficientValuation 3 (phiExpansion X (X ^ 2 - 3 : ℤ[X]) 0) = (1 : ℕ) := by
    rw [phiExpansion_X]
    exact hC (by norm_num) (by norm_num)
  have hv2 : coefficientValuation 3 (phiExpansion X (X ^ 2 - 3 : ℤ[X]) 2) = (0 : ℕ) := by
    rw [phiExpansion_X]
    exact hC (by norm_num) (by norm_num)
  have hne {i : ℕ} (hi : phiExpansion X (X ^ 2 - 3 : ℤ[X]) i ≠ 0) : i = 0 ∨ i = 2 := by
    by_contra! h
    exact hi (hz h.1 h.2)
  refine ⟨isPhiNewtonSide_iff.2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hv0, hv2, fun i v hv ↦ ?_⟩, fun s u d hS ↦ ?_, ?_⟩
  · rcases eq_or_ne i 0 with rfl | h0
    · rw [hv0, Nat.cast_inj] at hv
      subst hv
      exact ⟨le_rfl, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
    rcases eq_or_ne i 2 with rfl | h2
    · rw [hv2, Nat.cast_inj] at hv
      subst hv
      exact ⟨by norm_num, fun _ ↦ ⟨by norm_num, le_rfl⟩⟩
    rw [hz h0 h2, coefficientValuation_zero] at hv
    exact absurd hv (WithTop.top_ne_natCast v)
  · have hl := hne hS.phiExpansion_left_ne_zero
    have hr := hne hS.phiExpansion_right_ne_zero
    have hd := hS.d_pos
    obtain rfl : s = 0 := by omega
    have hu := hS.coefficientValuation_left
    rw [hv0, Nat.cast_inj] at hu
    have hle := hS.h_mul_d_le
    omega
  · simp only [phiResidualPolynomial_def, Finset.sum_range_succ, Finset.sum_range_zero,
      phiExpansion_X, phiResidualCoeff_C]
    simp [coeff_X_pow, ← C_mul_X_pow_eq_monomial]
    ring

-- README 2.18, degenerate case: the zero polynomial has no finite side.
example (s u e h d : ℕ) : ¬IsPhiNewtonSide 3 X 0 s u e h d :=
  not_isPhiNewtonSide_zero 3 X s u e h d

-- README 2.19, degenerate case: the zero polynomial gives the zero residual polynomial.
example (s u e h d : ℕ) : phiResidualPolynomial 3 X 0 s u e h d = 0 :=
  phiResidualPolynomial_zero_poly 3 X s u e h d

-- README 2.19, non-example: `(X - 3) ^ 2` has the side of slope `-1` from `(0, 2)` to `(2, 0)`,
-- and its residual polynomial on this side is `(Y - 1) ^ 2`, so it is not square-free.
example : IsPhiNewtonSide 3 X ((X - 3) ^ 2) 0 2 1 1 2 ∧
    phiResidualPolynomial 3 X ((X - 3) ^ 2) 0 2 1 1 2 = (X - 1) ^ 2 := by
  have hsq : (X - 3 : ℤ[X]) ^ 2 = X ^ 2 - 6 * X + 9 := by ring
  have hC {c : ℤ} {N : ℕ} (h1 : (3 : ℤ) ^ N ∣ c) (h2 : ¬(3 : ℤ) ^ (N + 1) ∣ c) :
      coefficientValuation 3 (C c) = N := by
    refine (coefficientValuation_eq_iff (by norm_num)).2 ⟨fun i ↦ ?_, 0, by simpa using h2⟩
    rw [coeff_C]
    split_ifs
    · simpa using h1
    · exact dvd_zero _
  have hv (i : ℕ) : coefficientValuation 3 (phiExpansion X ((X - 3 : ℤ[X]) ^ 2) i) =
      if i ≤ 2 then ((2 - i : ℕ) : WithTop ℕ) else ⊤ := by
    rw [phiExpansion_X, hsq]
    rcases i with _ | _ | _ | i
    · exact hC (by norm_num) (by norm_num)
    · simpa using hC (c := -6) (N := 1) (by norm_num) (by norm_num)
    · simpa [coeff_X_pow, coeff_X] using hC (c := 1) (N := 0) (by norm_num) (by norm_num)
    · simp [coeff_X_pow, coeff_X]
  refine ⟨isPhiNewtonSide_iff.2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simpa using hv 0, by simpa using hv 2, fun i v hi ↦ ?_⟩, ?_⟩
  · rw [hv] at hi
    split_ifs at hi with h
    · rw [Nat.cast_inj] at hi
      exact ⟨by omega, fun _ ↦ ⟨by omega, by omega⟩⟩
    · exact absurd hi.symm (WithTop.natCast_ne_top v)
  · simp only [phiResidualPolynomial_def, Finset.sum_range_succ, Finset.sum_range_zero,
      phiExpansion_X, phiResidualCoeff_C, hsq]
    simp [coeff_X_pow, coeff_X, ← C_mul_X_pow_eq_monomial, map_ofNat (AdjoinRoot.of _) 2,
      map_ofNat C 2]
    ring
