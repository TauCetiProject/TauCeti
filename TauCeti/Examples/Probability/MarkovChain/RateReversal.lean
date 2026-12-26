/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RateReversal
public import TauCeti.LinearAlgebra.Matrix.BirthDeath
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Example: reversing stationary chains with constant rates on three states

For constant rates `Q` with a stationary law `π` of nonzero masses, the reversed rates are the
constant matrix `Q.reversedRate π = D⁻¹ Qᵀ D`, with `D` the diagonal matrix of `π`, and the
reversed transition function is their propagator
(`TauCeti.Probability.reversedTransition_const_eq_propagator_reversedRate`). It is the forward
transition function exactly under detailed balance
(`TauCeti.Probability.reversedTransition_const_eq_propagator_iff`).

* The rates `[[-2, 1, 1], [0, -1, 1], [1, 0, -1]]` have the stationary law `(1/4, 1/4, 1/2)`.
  Their reversal is `[[-2, 0, 2], [1, -1, 0], [1/2, 1/2, -1]]`, which differs from them: the
  stationary chain is not reversible, and running it backwards gives the chain with the
  reversed rates.
* The birth–death generator `[[-1, 1, 0], [2, -3, 1], [0, 2, -2]]`, with birth rate `1` and death
  rate `2`, satisfies detailed balance for its stationary law `(4/7, 2/7, 1/7)`. It is its own
  reversal, and the stationary chain run backwards has the forward transition function.
-/

public section

noncomputable section

open Matrix TauCeti.Probability

namespace TauCeti.Examples.RateReversal

/-! ### A stationary chain that is not reversible -/

/-- The rates of the three-state chain that is stationary but not reversible. -/
def rates : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 1, 1; 0, -1, 1; 1, 0, -1]

/-- The stationary law `(1/4, 1/4, 1/2)` of `rates`. -/
def law : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- The reversal of `rates` at `law`. -/
def reversedRates : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 0, 2; 1, -1, 0; 1 / 2, 1 / 2, -1]

/-- No mass of `law` vanishes. -/
theorem law_ne_zero (i : Fin 3) : law i ≠ 0 := by
  fin_cases i <;> norm_num [law]

/-- `law` is stationary for `rates`. -/
theorem law_vecMul_rates : law ᵥ* rates = 0 := by
  ext j
  fin_cases j <;> norm_num [law, rates, vecMul, dotProduct, Fin.sum_univ_three]

/-- Reversing `rates` at `law` gives `reversedRates`. -/
theorem reversedRate_rates : rates.reversedRate law = reversedRates := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [reversedRate_apply_self_of_vecMul_eq_zero _ law_vecMul_rates i (law_ne_zero i)]
    fin_cases i <;> simp [rates, reversedRates]
  · rw [reversedRate_apply_of_ne _ _ hij]
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hij | norm_num [rates, reversedRates, law]

-- Reversal changes the rates, so detailed balance fails for the stationary law.
example : rates.reversedRate law ≠ rates ∧ ¬ rates.HasDetailedBalance law := by
  have hne : rates.reversedRate law ≠ rates := by
    rw [reversedRate_rates]
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [rates, reversedRates] at h01
  refine ⟨hne, fun h ↦ hne ((reversedRate_eq_self_iff (fun i ↦ ?_) law_ne_zero).mpr h)⟩
  fin_cases i <;> norm_num [rates, Fin.sum_univ_three]

-- Run backwards, the stationary chain is the chain with the constant reversed rates.
example (T u v : ℝ) :
    reversedTransition (fun _ ↦ rates) (fun _ ↦ law) T u v =
      propagator (fun _ ↦ reversedRates) u v := by
  rw [reversedTransition_const_eq_propagator_reversedRate law_ne_zero law_vecMul_rates,
    reversedRate_rates]

/-! ### A reversible birth–death chain -/

/-- The birth–death generator on `{0, 1, 2}` with birth rate `1` and death rate `2`. -/
def birthDeathRates : Matrix (Fin 3) (Fin 3) ℝ :=
  birthDeathGenerator 2 (fun _ ↦ 1) (fun _ ↦ 2)

/-- The stationary law `(4/7, 2/7, 1/7)` of `birthDeathRates`. -/
def birthDeathMasses : Fin 3 → ℝ := ![4 / 7, 2 / 7, 1 / 7]

/-- The birth–death generator is the matrix `[[-1, 1, 0], [2, -3, 1], [0, 2, -2]]`. -/
theorem birthDeathRates_eq : birthDeathRates = !![-1, 1, 0; 2, -3, 1; 0, 2, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [birthDeathRates, birthDeathGenerator_apply]

/-- No mass of `birthDeathMasses` vanishes. -/
theorem birthDeathMasses_ne_zero (i : Fin 3) : birthDeathMasses i ≠ 0 := by
  fin_cases i <;> norm_num [birthDeathMasses]

/-- The birth–death generator satisfies detailed balance for `birthDeathMasses`. -/
theorem hasDetailedBalance_birthDeathRates :
    birthDeathRates.HasDetailedBalance birthDeathMasses := by
  refine hasDetailedBalance_birthDeathGenerator_iff.mpr fun k ↦ ?_
  fin_cases k <;> norm_num [birthDeathMasses]

-- The birth–death generator is its own reversal at its stationary law.
example : birthDeathRates.reversedRate birthDeathMasses = birthDeathRates :=
  (reversedRate_eq_self_iff sum_birthDeathGenerator_apply birthDeathMasses_ne_zero).mpr
    hasDetailedBalance_birthDeathRates

-- Run backwards, the stationary birth–death chain has the forward transition function.
example (T u v : ℝ) (huv : u ≤ v) :
    reversedTransition (fun _ ↦ birthDeathRates) (fun _ ↦ birthDeathMasses) T u v =
      propagator (fun _ ↦ birthDeathRates) u v :=
  (reversedTransition_const_eq_propagator_iff birthDeathMasses_ne_zero T).mpr
    hasDetailedBalance_birthDeathRates u v huv

end TauCeti.Examples.RateReversal

end
