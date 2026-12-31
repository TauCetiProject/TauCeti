/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Basic

/-!
# Checks: the measure map at a tie

For `q = 3` the tangent vector `y = (1, 1, −2)` attains its maximal coordinate twice, so it lies in
no open model cell. Still the maximal-coordinate argument of
`TauCeti.modelMeasureMap_lt_of_forall_le` applies with either maximizing label, and gives
`Ψ_i(y) < Ψ_i(0)` for `i = 0` and `i = 1`; in particular `Ψ(y) ≠ Ψ(0)`.
-/

public section

noncomputable section

open TauCeti

namespace TauCeti.Examples.GaussianModelMeasureMap

/-- The tangent vector `(1, 1, −2)` of the simplex with three vertices. -/
def tieVector : simplexTangent (Fin 3) :=
  ⟨WithLp.toLp 2 ![1, 1, -2], by
    rw [mem_simplexTangent, Fin.sum_univ_three]
    norm_num⟩

/-- No open model cell contains `(1, 1, −2)`: its maximal coordinate is attained twice. -/
example (i : Fin 3) : tieVector ∉ modelCell 3 i := by
  fin_cases i <;> simp only [mem_modelCell, not_forall, not_lt]
  · exact ⟨1, by decide, by norm_num [tieVector]⟩
  · exact ⟨0, by decide, by norm_num [tieVector]⟩
  · exact ⟨0, by decide, by norm_num [tieVector]⟩

/-- The maximal coordinate of `(1, 1, −2)` is attained at the label `0`. -/
theorem tieVector_val_le_val_zero (j : Fin 3) : tieVector.val j ≤ tieVector.val 0 := by
  fin_cases j <;> norm_num [tieVector]

/-- The maximal coordinate of `(1, 1, −2)` is also attained at the label `1`. -/
theorem tieVector_val_le_val_one (j : Fin 3) : tieVector.val j ≤ tieVector.val 1 := by
  fin_cases j <;> norm_num [tieVector]

/-- The tie vector is not zero. -/
theorem tieVector_ne_zero : tieVector ≠ 0 := fun h => by
  have h0 := congrArg (fun z : simplexTangent (Fin 3) => z.val 0) h
  norm_num [tieVector] at h0

/-- At the tie, `Ψ_0(y) < Ψ_0(0)`. -/
example : modelMeasureMap 3 tieVector 0 < modelMeasureMap 3 0 0 :=
  modelMeasureMap_lt_of_forall_le tieVector_ne_zero fun j => by
    simpa using tieVector_val_le_val_zero j

/-- At the tie, also `Ψ_1(y) < Ψ_1(0)`. -/
example : modelMeasureMap 3 tieVector 1 < modelMeasureMap 3 0 1 :=
  modelMeasureMap_lt_of_forall_le tieVector_ne_zero fun j => by
    simpa using tieVector_val_le_val_one j

/-- The measure map of the three-cell model takes values in the open simplex. -/
example (x : simplexTangent (Fin 3)) :
    (∀ i, 0 < modelMeasureMap 3 x i) ∧ ∑ i, modelMeasureMap 3 x i = 1 :=
  ⟨modelMeasureMap_pos x, sum_modelMeasureMap (by norm_num) x⟩

end TauCeti.Examples.GaussianModelMeasureMap
