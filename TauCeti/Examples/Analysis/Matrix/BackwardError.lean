/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Matrix.BackwardError
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checks for the componentwise backward error

* With no rows the least `ε` is `0`.
* A row with zero denominator and nonzero residual makes the set of admissible `ε` empty, so the
  hypothesis `hzero` of `Matrix.isLeast_componentwise_backwardError` is needed.
* For `A = 1`, `y = (1, 1)`, `b = (2, 1)`, `E = |A|` and `f = |b|` the least `ε` is `1/3`.
* The zero-row check: for `A = [[1, 0], [0, 0]]`, `y = (1, 1)`, `b = (2, 0)` the least `ε` is `1/3`.
* With `E` or `f` negative in one entry the formula is not the least admissible `ε`.
-/

open Matrix

-- With no rows the conditions are empty and the least `ε` is `0`.
example {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (A : Matrix (Fin 0) n 𝕜) (y : n → 𝕜)
    (b : Fin 0 → 𝕜) (E : Matrix (Fin 0) n ℝ) (f : Fin 0 → ℝ) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix (Fin 0) n 𝕜) (Δb : Fin 0 → 𝕜),
      (∀ i j, ‖ΔA i j‖ ≤ ε * E i j) ∧ (∀ i, ‖Δb i‖ ≤ ε * f i) ∧ (A + ΔA) *ᵥ y = b + Δb} 0 := by
  have h := isLeast_componentwise_backwardError A y b E f (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0)
  rwa [Real.iSup_of_isEmpty] at h

-- `A = 0`, `y = 0`, `b = 1`, `E = 0`, `f = 0`: the only row has denominator `0` and residual `1`,
-- and no admissible perturbation exists.
example : {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix (Fin 1) (Fin 1) ℝ) (Δb : Fin 1 → ℝ),
    (∀ i j, ‖ΔA i j‖ ≤ ε * (0 : Matrix (Fin 1) (Fin 1) ℝ) i j) ∧
    (∀ i, ‖Δb i‖ ≤ ε * (0 : Fin 1 → ℝ) i) ∧
    ((0 : Matrix (Fin 1) (Fin 1) ℝ) + ΔA) *ᵥ 0 = 1 + Δb} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ε ⟨_, ΔA, Δb, hΔA, hΔb, h⟩ => ?_
  have := norm_sub_mulVec_apply_le (hΔA 0) (hΔb 0) (congrFun h 0)
  norm_num at this

-- `A = 1`, `y = (1, 1)`, `b = (2, 1)`, `E = |A|`, `f = |b|`: the residual is `(1, 0)`, the
-- denominators are `(3, 2)`, and the least `ε` is `1/3`.
example : IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix (Fin 2) (Fin 2) ℝ) (Δb : Fin 2 → ℝ),
    (∀ i j, ‖ΔA i j‖ ≤ ε * !![1, 0; 0, 1] i j) ∧ (∀ i, ‖Δb i‖ ≤ ε * ![2, 1] i) ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) + ΔA) *ᵥ ![1, 1] = ![2, 1] + Δb} (1 / 3) := by
  have hE : ∀ i j, (0 : ℝ) ≤ !![1, 0; 0, 1] i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  have hf : ∀ i, (0 : ℝ) ≤ ![2, 1] i := fun i => by fin_cases i <;> norm_num
  have h := isLeast_componentwise_backwardError 1 ![(1 : ℝ), 1] ![2, 1] !![1, 0; 0, 1] ![2, 1]
    hE hf (fun i hi => by fin_cases i <;> norm_num [Fin.sum_univ_two] at hi)
  have hval : ∀ i : Fin 2, ‖(![(2 : ℝ), 1] - (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1]) i‖ /
      (∑ j, !![(1 : ℝ), 0; 0, 1] i j * ‖![(1 : ℝ), 1] j‖ + ![(2 : ℝ), 1] i) =
      ![1 / 3, 0] i := fun i => by
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  have hv : (⨆ i, ![(1 / 3 : ℝ), 0] i) = 1 / 3 :=
    le_antisymm (Real.iSup_le (fun i => by fin_cases i <;> norm_num) (by norm_num))
      (le_ciSup (f := ![(1 / 3 : ℝ), 0]) (Set.finite_range _).bddAbove 0)
  rwa [iSup_congr hval, hv] at h

-- A zero row is allowed: `A = [[1, 0], [0, 0]]`, `y = (1, 1)`, `b = (2, 0)`, `E = |A|`, `f = |b|`.
-- The denominators are `(3, 0)`, the residual is `(1, 0)`, and the least `ε` is `1/3`.
example : IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix (Fin 2) (Fin 2) ℝ) (Δb : Fin 2 → ℝ),
    (∀ i j, ‖ΔA i j‖ ≤ ε * !![1, 0; 0, 0] i j) ∧ (∀ i, ‖Δb i‖ ≤ ε * ![2, 0] i) ∧
    (!![(1 : ℝ), 0; 0, 0] + ΔA) *ᵥ ![1, 1] = ![2, 0] + Δb} (1 / 3) := by
  have hE : ∀ i j, (0 : ℝ) ≤ !![1, 0; 0, 0] i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  have hf : ∀ i, (0 : ℝ) ≤ ![2, 0] i := fun i => by fin_cases i <;> norm_num
  have h := isLeast_componentwise_backwardError !![(1 : ℝ), 0; 0, 0] ![1, 1] ![2, 0]
    !![1, 0; 0, 0] ![2, 0] hE hf
    (fun i hi => by
      fin_cases i
      · norm_num [Fin.sum_univ_two] at hi
      · norm_num [Fin.sum_univ_two, mulVec, dotProduct])
  have hval : ∀ i : Fin 2, ‖(![(2 : ℝ), 0] - !![(1 : ℝ), 0; 0, 0] *ᵥ ![1, 1]) i‖ /
      (∑ j, !![(1 : ℝ), 0; 0, 0] i j * ‖![(1 : ℝ), 1] j‖ + ![(2 : ℝ), 0] i) =
      ![1 / 3, 0] i := fun i => by
    fin_cases i <;> norm_num [Fin.sum_univ_two, mulVec, dotProduct]
  have hv : (⨆ i, ![(1 / 3 : ℝ), 0] i) = 1 / 3 :=
    le_antisymm (Real.iSup_le (fun i => by fin_cases i <;> norm_num) (by norm_num))
      (le_ciSup (f := ![(1 / 3 : ℝ), 0]) (Set.finite_range _).bddAbove 0)
  rwa [iSup_congr hval, hv] at h

-- `hE` is needed: for `A = 0`, `y = 1`, `b = 1`, `E = -1`, `f = 2` the formula gives
-- `1 / (-1 + 2) = 1`, but `‖ΔA 0 0‖ ≤ 1 * (-1)` is impossible, so `1` is not admissible.
example : ¬ IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix (Fin 1) (Fin 1) ℝ) (Δb : Fin 1 → ℝ),
    (∀ i j, ‖ΔA i j‖ ≤ ε * (-1 : ℝ)) ∧ (∀ i, ‖Δb i‖ ≤ ε * (2 : ℝ)) ∧
    ((0 : Matrix (Fin 1) (Fin 1) ℝ) + ΔA) *ᵥ 1 = 1 + Δb} 1 := by
  rintro ⟨⟨_, ΔA, _, hΔA, _⟩, _⟩
  linarith [hΔA 0 0, norm_nonneg (ΔA 0 0)]

-- `hf` is needed: for `A = 0`, `y = 1`, `b = 1`, `E = 2`, `f = -1` the formula gives
-- `1 / (2 - 1) = 1`, but `‖Δb 0‖ ≤ 1 * (-1)` is impossible, so `1` is not admissible.
example : ¬ IsLeast {ε : ℝ | 0 ≤ ε ∧ ∃ (ΔA : Matrix (Fin 1) (Fin 1) ℝ) (Δb : Fin 1 → ℝ),
    (∀ i j, ‖ΔA i j‖ ≤ ε * (2 : ℝ)) ∧ (∀ i, ‖Δb i‖ ≤ ε * (-1 : ℝ)) ∧
    ((0 : Matrix (Fin 1) (Fin 1) ℝ) + ΔA) *ᵥ 1 = 1 + Δb} 1 := by
  rintro ⟨⟨_, _, Δb, _, hΔb, _⟩, _⟩
  linarith [hΔb 0, norm_nonneg (Δb 0)]
