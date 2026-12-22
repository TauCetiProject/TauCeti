/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ConditionNumber
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import Mathlib.Tactic.NormNum

/-!
# Checks for the spectral condition number

Two real diagonal matrices of order `2`, read through
`Matrix.conditionNumber_eq_singularValues_div`:

* `diag(1, 1/2)` has singular values `1, 1/2` and spectral condition number `2`;
* the singular matrix `diag(1, 0)` has singular values `1, 0`, and both sides of the identity are
  the junk value `0`: the condition number of a non-unit is `0`, and `σ₀ / σ₁ = 1 / 0 = 0`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.Examples.ConditionNumber

/-- The singular values of `diag(1, 1/2)` are `1, 1/2`. -/
theorem singularValues_toEuclideanLin_diagonal_one_half :
    (toEuclideanLin (diagonal ![(1 : ℝ), 1 / 2])).singularValues =
      Finsupp.single 0 1 + Finsupp.single 1 (1 / 2) := by
  rw [toEuclideanLin_eq_toLin_orthonormal,
    singularValues_toLin_diagonal_fin_two _ (by norm_num)]
  norm_num

/-- The spectral condition number of `diag(1, 1/2)` is `2`. -/
theorem conditionNumber_diagonal_one_half :
    conditionNumber (diagonal ![(1 : ℝ), 1 / 2]) = 2 := by
  rw [conditionNumber_eq_singularValues_div, singularValues_toEuclideanLin_diagonal_one_half]
  norm_num

/-- The singular values of the singular matrix `diag(1, 0)` are `1, 0`. -/
theorem singularValues_toEuclideanLin_diagonal_one_zero :
    (toEuclideanLin (diagonal ![(1 : ℝ), 0])).singularValues =
      Finsupp.single 0 1 + Finsupp.single 1 0 := by
  rw [toEuclideanLin_eq_toLin_orthonormal,
    singularValues_toLin_diagonal_fin_two _ (by norm_num)]
  norm_num

/-- At the singular matrix `diag(1, 0)` the singular value ratio `σ₀ / σ₁ = 1 / 0` is the junk
value `0`, which is the condition number of a non-unit. -/
theorem conditionNumber_diagonal_one_zero :
    conditionNumber (diagonal ![(1 : ℝ), 0]) = 0 := by
  rw [conditionNumber_eq_singularValues_div, singularValues_toEuclideanLin_diagonal_one_zero]
  simp

end TauCeti.Examples.ConditionNumber
