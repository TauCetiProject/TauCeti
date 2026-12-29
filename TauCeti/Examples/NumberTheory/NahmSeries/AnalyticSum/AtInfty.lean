/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.NahmSeries.AnalyticSum.AtInfty

/-!
# Multiplicity and branching of the first term of a Nahm sum

For `A = 2`, `B = -3`, `C = 5`, the terms at indices one and two both contribute
to the first coefficient. In rank zero a half-integral constant shift gives a
sum whose sign changes when the upper half-plane coordinate is increased by one.
-/

open Complex Matrix UpperHalfPlane
open scoped Real

namespace TauCeti.Examples

/-- The sum with exponent `n² - 3n + 5` starts with `2q³`. -/
example :
    let D : NahmDatum ℝ (Fin 1) :=
      ⟨!![2], ![-3], 5, (Matrix.posDef_fin_one_iff _).mpr (by norm_num)⟩
    orderAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) = 3 ∧
      UpperHalfPlane.leadingCoeffAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) = 2 := by
  intro D
  let Q := fun n : Fin 1 → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)
  have hQ (n : Fin 1 → ℕ) : Q n = ((n 0 : ℝ) - 1) * (n 0 - 2 : ℝ) + 3 := by
    norm_num [Q, D, quadraticExponent_def, mulVec, dotProduct]
    ring
  have hmin : D.minExponent = 3 := by
    refine le_antisymm ((D.minExponent_le 1).trans_eq ((hQ 1).trans (by norm_num)))
      (D.le_minExponent_iff.mpr fun n ↦ ?_)
    refine le_of_le_of_eq ?_ (hQ n).symm
    refine le_add_of_nonneg_left ?_
    rcases le_or_gt (n 0) 1 with h | h
    · have h' : (n 0 : ℝ) ≤ 1 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (2 : ℝ) ≤ n 0 := by exact_mod_cast Nat.succ_le_of_lt h
      exact mul_nonneg (by linarith) (by linarith)
  have hset : {n | Q n = 3} = ({1, 2} : Set (Fin 1 → ℕ)) := by
    ext n
    simp only [Set.mem_ofPred_eq, hQ, add_eq_right, mul_eq_zero, sub_eq_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    simp only [funext_iff, Fin.forall_fin_one, Pi.ofNat_apply]
    norm_cast
  rw [orderAtInfty_analyticNahmSum, leadingCoeffAtInfty_analyticNahmSum, hmin, hset,
    Set.ncard_pair (by norm_num [funext_iff, Fin.forall_fin_one])]
  constructor <;> norm_cast

/-- The rank-zero sum with `C = 1/2` changes sign over the same value of `q`. -/
example (D : NahmDatum ℝ (Fin 0)) (hC : D.C = 1 / 2) (τ : ℂ) :
    analyticNahmSum D (τ + 1) = -analyticNahmSum D τ := by
  simp only [analyticNahmSum_of_isEmpty, hC, ofReal_div, ofReal_one, ofReal_ofNat]
  rw [mul_add, mul_one, show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, exp_add_pi_mul_I]

end TauCeti.Examples
