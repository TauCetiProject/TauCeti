/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.Hopfield.Energy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Examples: long chains of changing updates in small Hopfield networks

For symmetric weights with nonnegative diagonal, every single-unit update that changes a
configuration strictly lowers the energy (`Matrix.IsSymm.hopfieldEnergy_asyncUpdate_lt`), so
the initial configuration and those met just after the changes along a schedule are pairwise
distinct: `m` changes give `m + 1` distinct configurations among the `2 ^ n` configurations on
`n` units, hence at most `2 ^ n - 1` changes. The networks below attain this bound on one and two
units, and make `2 ^ 3 - 2 = 6` changes on three units. Recall that the spin of a unit is `1`
when its bit is `false` and `-1` when it is `true`, and that units are numbered from `0`.

* *One unit.* With zero weight and threshold `1`, updating the unit at spin `-1` flips it, and
  the energy falls from `1` to `-1`: one change, the bound `2 ^ 1 - 1`.
* *Two units.* With off-diagonal weights `-1`, zero diagonal and thresholds `(0, -2)`, the
  schedule `0, 1, 0` from spins `(1, 1)` changes the configuration three times, through spins
  `(-1, 1)`, `(-1, -1)` and `(1, -1)`, with energies `3, 1, -1, -3`. The trajectory visits all
  four configurations, and three is the bound `2 ^ 2 - 1`.
* *Three units.* With all off-diagonal weights `-1`, zero diagonal and thresholds `(-3, -1, 1)`,
  the schedule `2, 1, 0, 1, 2, 1` from spins `(1, 1, 1)` changes the configuration six times,
  with energies `6, 4, 2, 0, -2, -4, -6`. Six is `2 ^ 3 - 2`, one less than the bound; this
  file does not prove that seven changes are impossible on three units.

Each trajectory is written with `List.scanl`, which lists the configuration before the first
update and after each update of the schedule. The theorems
`TauCeti.Examples.HopfieldChanges.exists_isSymm_asyncUpdate_ne_fin_one`,
`TauCeti.Examples.HopfieldChanges.exists_isSymm_asyncUpdate_ne_fin_two` and
`TauCeti.Examples.HopfieldChanges.exists_isSymm_asyncUpdate_ne_fin_three` record the conclusion
in terms of single-unit updates alone: for a network with symmetric weights and nonnegative
diagonal, a sequence `y 0, …, y m` with `y (k + 1) = W.asyncUpdate θ (u k) (y k) ≠ y k` for
every `k < m`, where `m` is `1`, `3` and `6`.
-/

public section

open Matrix TauCeti

namespace TauCeti.Examples.HopfieldChanges

/-! ### One unit -/

/-- The one-unit trajectory with zero weight and threshold `1` flips the unit from spin `-1` to
spin `1`. -/
theorem scanl_asyncUpdate_fin_one :
    [0].scanl (fun x i ↦ asyncUpdate (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 i x) ![true] =
      [![true], ![false]] := by
  simp only [List.scanl_cons, List.scanl_nil, List.cons.injEq, and_true, true_and]
  funext j
  fin_cases j
  norm_num [spin_def]

/-- The energies along the one-unit trajectory are `1, -1`. -/
theorem map_hopfieldEnergy_fin_one :
    [![true], ![false]].map (hopfieldEnergy (0 : Matrix (Fin 1) (Fin 1) ℝ) 1) = [1, -1] := by
  norm_num [hopfieldEnergy_def, ising_def, spin_def]

/-- On one unit, a symmetric network with nonnegative diagonal admits a changing update: the
bound `2 ^ 1 - 1` on the number of changes is attained. -/
theorem exists_isSymm_asyncUpdate_ne_fin_one :
    ∃ (W : Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ), W.IsSymm ∧ (∀ i, 0 ≤ W i i) ∧
      ∃ (u : ℕ → Fin 1) (y : ℕ → Fin 1 → Bool),
        (∀ k < 2 ^ 1 - 1, y (k + 1) = W.asyncUpdate θ (u k) (y k)) ∧
          ∀ k < 2 ^ 1 - 1, y (k + 1) ≠ y k := by
  refine ⟨0, 1, isSymm_zero, fun _ ↦ le_rfl, fun k ↦ [0].getD k 0,
    fun k ↦ ([0].scanl (fun x i ↦ asyncUpdate 0 1 i x) ![true]).getD k ![true],
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain rfl : k = 0 := by omega
    simp
  · obtain rfl : k = 0 := by omega
    simp only [scanl_asyncUpdate_fin_one]
    decide

/-! ### Two units -/

/-- The two-unit trajectory with off-diagonal weights `-1` and thresholds `(0, -2)`, under the
schedule `0, 1, 0` from spins `(1, 1)`, passes through spins `(-1, 1)`, `(-1, -1)` and
`(1, -1)`. -/
theorem scanl_asyncUpdate_fin_two :
    [0, 1, 0].scanl (fun x i ↦ asyncUpdate !![0, -1; -1, 0] ![0, -2] i x) ![false, false] =
      [![false, false], ![true, false], ![true, true], ![false, true]] := by
  simp only [List.scanl_cons, List.scanl_nil, List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext j
    fin_cases j <;> norm_num [localField_def, mulVec, dotProduct, Fin.sum_univ_two, spin_def]

/-- The energies along the two-unit trajectory are `3, 1, -1, -3`. -/
theorem map_hopfieldEnergy_fin_two :
    [![false, false], ![true, false], ![true, true], ![false, true]].map
      (hopfieldEnergy !![0, -1; -1, 0] ![0, -2]) = [3, 1, -1, -3] := by
  norm_num [hopfieldEnergy_def, ising_def, Fin.sum_univ_two, spin_def]

/-- The four configurations of the two-unit trajectory are distinct, so it visits every
configuration of two units exactly once. -/
theorem nodup_scanl_asyncUpdate_fin_two :
    ([0, 1, 0].scanl (fun x i ↦ asyncUpdate !![0, -1; -1, 0] ![0, -2] i x)
      ![false, false]).Nodup := by
  rw [scanl_asyncUpdate_fin_two]
  decide

/-- On two units, a symmetric network with nonnegative diagonal admits a sequence of three
changing updates: the bound `2 ^ 2 - 1` on the number of changes is attained. -/
theorem exists_isSymm_asyncUpdate_ne_fin_two :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin 2 → ℝ), W.IsSymm ∧ (∀ i, 0 ≤ W i i) ∧
      ∃ (u : ℕ → Fin 2) (y : ℕ → Fin 2 → Bool),
        (∀ k < 2 ^ 2 - 1, y (k + 1) = W.asyncUpdate θ (u k) (y k)) ∧
          ∀ k < 2 ^ 2 - 1, y (k + 1) ≠ y k := by
  refine ⟨!![0, -1; -1, 0], ![0, -2], ?_, fun i ↦ by fin_cases i <;> simp,
    fun k ↦ [0, 1, 0].getD k 0,
    fun k ↦ ([0, 1, 0].scanl (fun x i ↦ asyncUpdate !![0, -1; -1, 0] ![0, -2] i x)
      ![false, false]).getD k ![false, false], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · interval_cases k <;> simp
  · simp only [scanl_asyncUpdate_fin_two]
    interval_cases k <;> decide

/-! ### Three units -/

/-- The three-unit trajectory with all off-diagonal weights `-1` and thresholds `(-3, -1, 1)`,
under the schedule `2, 1, 0, 1, 2, 1` from spins `(1, 1, 1)`, passes through spins
`(1, 1, -1)`, `(1, -1, -1)`, `(-1, -1, -1)`, `(-1, 1, -1)`, `(-1, 1, 1)` and `(-1, -1, 1)`. -/
theorem scanl_asyncUpdate_fin_three :
    [2, 1, 0, 1, 2, 1].scanl
        (fun x i ↦ asyncUpdate !![0, -1, -1; -1, 0, -1; -1, -1, 0] ![-3, -1, 1] i x)
        ![false, false, false] =
      [![false, false, false], ![false, false, true], ![false, true, true], ![true, true, true],
        ![true, false, true], ![true, false, false], ![true, true, false]] := by
  simp only [List.scanl_cons, List.scanl_nil, List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext j
    fin_cases j <;> norm_num [localField_def, mulVec, dotProduct, Fin.sum_univ_three, spin_def]

/-- The energies along the three-unit trajectory are `6, 4, 2, 0, -2, -4, -6`. -/
theorem map_hopfieldEnergy_fin_three :
    [![false, false, false], ![false, false, true], ![false, true, true], ![true, true, true],
        ![true, false, true], ![true, false, false], ![true, true, false]].map
      (hopfieldEnergy !![0, -1, -1; -1, 0, -1; -1, -1, 0] ![-3, -1, 1]) =
      [6, 4, 2, 0, -2, -4, -6] := by
  norm_num [hopfieldEnergy_def, ising_def, Fin.sum_univ_three, spin_def]

/-- On three units, a symmetric network with nonnegative diagonal admits a sequence of
`2 ^ 3 - 2 = 6` changing updates. -/
theorem exists_isSymm_asyncUpdate_ne_fin_three :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (θ : Fin 3 → ℝ), W.IsSymm ∧ (∀ i, 0 ≤ W i i) ∧
      ∃ (u : ℕ → Fin 3) (y : ℕ → Fin 3 → Bool),
        (∀ k < 2 ^ 3 - 2, y (k + 1) = W.asyncUpdate θ (u k) (y k)) ∧
          ∀ k < 2 ^ 3 - 2, y (k + 1) ≠ y k := by
  refine ⟨!![0, -1, -1; -1, 0, -1; -1, -1, 0], ![-3, -1, 1], ?_, fun i ↦ by fin_cases i <;> simp,
    fun k ↦ [2, 1, 0, 1, 2, 1].getD k 0,
    fun k ↦ ([2, 1, 0, 1, 2, 1].scanl
      (fun x i ↦ asyncUpdate !![0, -1, -1; -1, 0, -1; -1, -1, 0] ![-3, -1, 1] i x)
      ![false, false, false]).getD k ![false, false, false], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · interval_cases k <;> simp
  · simp only [scanl_asyncUpdate_fin_three]
    interval_cases k <;> decide

end TauCeti.Examples.HopfieldChanges
