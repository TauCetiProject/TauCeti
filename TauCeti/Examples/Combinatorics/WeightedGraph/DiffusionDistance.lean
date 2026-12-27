/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
public import TauCeti.Combinatorics.WeightedGraph.DiffusionDistance

/-!
# Examples of random walks and diffusion distances

The walk on the path with three vertices, on the triangle and on a graph with a loop. On the path
the endpoints are at squared diffusion distance `8` at time `0` and `0` at time `1`, since both
walks are then at the middle vertex. The eigenfunctions of the path are `(1, 1, 1)`,
`√2 (1, 0, -1)` and `(1, -1, 1)`, with eigenvalues `1`, `0` and `-1`.
-/

public section

open Finset Matrix

namespace TauCeti.Examples.DiffusionDistance

open TauCeti WeightedGraph

/-- The path on three vertices. -/
abbrev path : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

/-- The triangle. -/
abbrev triangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- The degrees of the path. -/
theorem degree_path : degree path = ![1, 2, 1] := by
  ext i
  fin_cases i <;> norm_num [degree_def, Fin.sum_univ_three]

/-- The transition matrix of the walk on the path. -/
theorem transitionMatrix_path :
    transitionMatrix path = !![0, 1, 0; 1/2, 0, 1/2; 0, 1, 0] := by
  ext i j
  rw [transitionMatrix_apply, degree_path]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The stationary law of the path. -/
theorem stationary_path : stationary path = ![1/4, 1/2, 1/4] := by
  ext i
  rw [stationary_def, graphVolume_univ, degree_path]
  fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- The path is a weighted graph. -/
theorem isWeightedGraph_path : IsWeightedGraph path where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The law `(1/4, 1/2, 1/4)` is stationary for the walk on the path. -/
example : ![1/4, 1/2, 1/4] ᵥ* transitionMatrix path = ![1/4, 1/2, 1/4] := by
  rw [← stationary_path, stationary_vecMul_transitionMatrix isWeightedGraph_path]

/-- A loop is a holding probability. -/
example : transitionMatrix (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1/2, 1/2; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitionMatrix_apply, degree_def, Fin.sum_univ_two]

/-- The stationary law of the triangle is uniform. -/
example (i : Fin 3) : stationary triangle i = 1 / 3 := by
  rw [stationary_def, graphVolume_univ]
  fin_cases i <;> norm_num [degree_def, Fin.sum_univ_three]

/-- At time `0` the endpoints of the path are at squared distance `8`. -/
example : diffusionDistSq path 0 0 2 = 8 := by
  rw [diffusionDistSq_time_zero _ (by decide), stationary_path]
  norm_num

/-- At time `1` the endpoints of the path are at distance `0`, although they are distinct. -/
example : diffusionDistSq path 1 0 2 = 0 := by
  rw [diffusionDistSq_def, pow_one, transitionMatrix_path, stationary_path]
  norm_num [Fin.sum_univ_three]

/-- At time `1` an endpoint and the middle vertex of the path are at squared distance `4`. -/
example : diffusionDistSq path 1 0 1 = 4 := by
  rw [diffusionDistSq_def, pow_one, transitionMatrix_path, stationary_path]
  norm_num [Fin.sum_univ_three]

/-- The eigenfunctions of the path give the same value `4` through the spectral formula. -/
example : diffusionDistSq path 1 0 1 = 4 := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h := diffusionDistSq_eq_sum rfl (W := path) (lam := ![1, 0, -1])
    (ψ := ![![1, 1, 1], ![√2, 0, -√2], ![1, -1, 1]])
    (fun j ↦ by
      rw [transitionMatrix_path]
      ext i
      fin_cases j <;> fin_cases i <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_three])
    (fun j l ↦ by
      rw [stationary_path]
      fin_cases j <;> fin_cases l <;> norm_num [Fin.sum_univ_three]
      linarith) 1 0 1
  rw [h]
  norm_num [Fin.sum_univ_three]

end TauCeti.Examples.DiffusionDistance
