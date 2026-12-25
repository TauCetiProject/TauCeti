/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.PPartition.Cone
import TauCeti.Combinatorics.Enumerative.PPartition.MvGeneratingFunction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Worked checks for the cones and generating functions of P-partitions

These examples evaluate the parametrization of a cone and the numerators and denominators of its
generating function on small labelled chains. They fix the conventions: descents are counted from
`0`, and the variable of the largest element occurs in every `s_i`.
-/

open TauCeti MvPowerSeries Finset

/-- On the chain `0 < 1 < 2` labelled `2, 1, 0`, every step is a descent, and the smallest function
in the cone is `0, 1, 2`. -/
example : (pPartitionConeEquiv (![2, 1, 0] : Fin 3 → ℕ) (Equiv.refl _) 0).val = ![0, 1, 2] := by
  have hD : descentSet (![2, 1, 0] : Fin 3 → ℕ) = {0, 1} := by
    ext i
    by_cases hi : i < 2
    · interval_cases i <;> simp
    · simp [show ¬ i + 1 < 3 by omega, show i ≠ 0 ∧ i ≠ 1 by omega]
  ext k
  rw [← Equiv.refl_apply k, pPartitionConeEquiv_apply_apply, Equiv.coe_refl, Function.comp_id, hD]
  fin_cases k <;> decide

/-- The word `1, 0, 2` descends only at its first step, so the function with coordinates `a` in the
cone has the values `a 0`, `a 0 + a 1 + 1` and `a 0 + a 1 + a 2 + 1`; here `a = 5, 7, 11`. -/
example : (pPartitionConeEquiv (![1, 0, 2] : Fin 3 → ℕ) (Equiv.refl _) ![5, 7, 11]).val =
    ![5, 13, 24] := by
  have hD : descentSet (![1, 0, 2] : Fin 3 → ℕ) = {0} := by
    ext i
    by_cases hi : i < 2
    · interval_cases i <;> simp
    · simp [show ¬ i + 1 < 3 by omega, show i ≠ 0 by omega]
  ext k
  rw [← Equiv.refl_apply k, pPartitionConeEquiv_apply_apply, Equiv.coe_refl, Function.comp_id, hD]
  fin_cases k <;> decide

/-- On the chain `0 < 1` with a natural labelling, `F (1 - x₀ x₁) (1 - x₁) = 1`. -/
example : pPartitionMvGenFun ℤ (![0, 1] : Fin 2 → ℕ) * ((1 - X 0 * X 1) * (1 - X 1)) = 1 := by
  have hD : descentSet (![0, 1] : Fin 2 → ℕ) = ∅ := by
    ext i
    by_cases hi : i < 1
    · interval_cases i
      simp
    · simp [show ¬ i + 1 < 2 by omega]
  have h := pPartitionConeMvGenFun_mul_pPartitionConeDenom ℤ (![0, 1] : Fin 2 → ℕ) (Equiv.refl _)
  simpa [coe_pPartitionConeDenom, pPartitionConeNum_def, hD,
    suffixMonomial_def, prod_filter, Fin.prod_univ_two] using h

/-- On the chain `0 < 1` with the labels exchanged the increase is strict, and the numerator is
`x₁`, the variable of the larger element. -/
example : pPartitionMvGenFun ℤ (![1, 0] : Fin 2 → ℕ) * ((1 - X 0 * X 1) * (1 - X 1)) = X 1 := by
  have hD : descentSet (![1, 0] : Fin 2 → ℕ) = {0} := by
    ext i
    by_cases hi : i < 1
    · interval_cases i
      simp
    · simp [show ¬ i + 1 < 2 by omega, show i ≠ 0 by omega]
  have h := pPartitionConeMvGenFun_mul_pPartitionConeDenom ℤ (![1, 0] : Fin 2 → ℕ) (Equiv.refl _)
  simpa [coe_pPartitionConeDenom, pPartitionConeNum_def, hD,
    suffixMonomial_def, prod_filter, Fin.prod_univ_two] using h
