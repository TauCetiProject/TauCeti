/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Capelli

/-!
# The Capelli invariants in small rank

Checks of the normalization of `TauCeti.capelliInvariant` and `TauCeti.capelliEigenvalue`: the
invariants of `gl 1` and `gl 2` in terms of the matrix units, their eigenvalues at the weights
`(-1)`, `(2, 1)` and `(3, 2)`, the effect of a determinant twist on them, and the conventions in
rank zero.
-/

open Matrix UniversalEnvelopingAlgebra

namespace TauCeti.Examples

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.isLieAbelian_of_commRing

/-- In rank zero the Capelli polynomial is `1`: the only nonzero invariant is `C₀ = 1`. -/
example : capelliPolynomial ℤ 0 = 1 ∧ capelliInvariant ℤ 0 1 = 0 := by
  simp [capelliPolynomial_eq_sum]

/-- The invariant `C₁` of `gl 1` is the generator `E₀₀`. -/
example : capelliInvariant ℤ 1 1 = ι ℤ (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  rw [capelliInvariant_of_le ℤ le_rfl, capelliPolynomial_def, quantumMinorPoly_eq_columnDet]
  simp

/-- The last invariant of `gl 2` is `E₀₀ (E₁₁ - 1) - E₁₀ E₀₁`: the factors of a product come from
the columns in increasing order, and column `1` carries the shift. -/
example : capelliInvariant ℤ 2 2 =
    ι ℤ (single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) * (ι ℤ (single 1 1 1) - 1) -
      ι ℤ (single 1 0 1) * ι ℤ (single 0 1 1) := by
  rw [capelliInvariant_of_le ℤ le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
    ← map_zero (algebraMap ℤ _), eval_capelliPolynomial, quantumMinor_eq_columnDet]
  simp [columnDet_succ_column_zero, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- The weight `(-1)` of `gl 1`, the inverse of the determinant, has eigenvalue `-1`. -/
example : capelliEigenvalue (![-1] : Fin 1 → ℤ) 1 = -1 := by simp

/-- At the weight `(2, 1)` of `gl 2` the shifted weight is `(2, 0)`, so `C₁` and `C₂` act by `2`
and `0`. -/
example : capelliEigenvalue (![2, 1] : Fin 2 → ℤ) 1 = 2 ∧
    capelliEigenvalue (![2, 1] : Fin 2 → ℤ) 2 = 0 := by
  simp [capelliEigenvalue_self]

/-- Twisting by the determinant moves the weight `(2, 1)` to `(3, 2)`, where `C₁` and `C₂` act by
`4` and `3`. -/
example : capelliEigenvalue (![3, 2] : Fin 2 → ℤ) 1 = 4 ∧
    capelliEigenvalue (![3, 2] : Fin 2 → ℤ) 2 = 3 := by
  simp [capelliEigenvalue_self]

/-- The determinant shift of `C₂` for `gl 2` is `C₂ + t C₁ + t²`. At `t = 1` and the weight
`(2, 1)` this is `0 + 2 + 1 = 3`, the eigenvalue at `(3, 2)`. -/
example {K : Type*} [CommRing K] (t : K) :
    (t • traceLieCharacter K (Fin 2)).envelopingShift (capelliInvariant K 2 2) =
      capelliInvariant K 2 2 + t • capelliInvariant K 2 1 + algebraMap K _ (t ^ 2) := by
  rw [envelopingShift_traceLieCharacter_capelliInvariant, Algebra.algebraMap_eq_smul_one]
  simp [Finset.sum_range_succ]
  abel

end TauCeti.Examples
