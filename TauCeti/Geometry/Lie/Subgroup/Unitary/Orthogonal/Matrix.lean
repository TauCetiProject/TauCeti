/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Unitary
import Mathlib.Tactic.FinCases

/-!
# The Lie algebra of `O(n)` as real skew-symmetric matrices

The real orthogonal group `O(n) = orthogonalGroup n ℝ` is the unitary group of the real matrices,
so its Lie algebra is identified with the skew-adjoint real matrices (`Unitary.lieAlgebraEquiv`),
that is, with the skew-symmetric ones. For `n = 2` these are the multiples of
`J = !![0, 1; -1, 0]`.

## Main results

* `TauCeti.transpose_lieAlgebraEquiv_orthogonalGroup`: the matrix of a tangent vector to `O(n)` at
  `1` is skew-symmetric.
* `TauCeti.lieAlgebraEquiv_orthogonalGroup_fin_two`: the matrix of a tangent vector to `O(2)` at
  `1` is `!![0, a; -a, 0]`.
-/

public section

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of a tangent vector to `O(n)` at `1` is skew-symmetric. -/
theorem transpose_lieAlgebraEquiv_orthogonalGroup
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℝ)) (orthogonalGroup n ℝ)) :
    (Unitary.lieAlgebraEquiv (Matrix n n ℝ) ξ : Matrix n n ℝ)ᵀ =
      -(Unitary.lieAlgebraEquiv (Matrix n n ℝ) ξ : Matrix n n ℝ) := by
  have h := skewAdjoint.mem_iff.1 (skewAdjoint.mem_lieSubalgebra.1
    (Unitary.lieAlgebraEquiv (Matrix n n ℝ) ξ).property)
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- The real matrix of a tangent vector to `O(2)` at `1` is a multiple of `J = !![0, 1; -1, 0]`. -/
theorem lieAlgebraEquiv_orthogonalGroup_fin_two
    (ξ : GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ)) :
    (Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, (Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
        -(Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) 0 1,
        0] := by
  have h := transpose_lieAlgebraEquiv_orthogonalGroup ξ
  generalize (Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) = A
    at h ⊢
  have h00 : A 0 0 = 0 := by simpa [self_eq_neg] using congr($h 0 0)
  have h11 : A 1 1 = 0 := by simpa [self_eq_neg] using congr($h 1 1)
  have h10 : A 1 0 = -A 0 1 := by simpa using congr($h 0 1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]

end TauCeti
