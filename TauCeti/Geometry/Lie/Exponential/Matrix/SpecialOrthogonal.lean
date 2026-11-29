/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.OneParameter
public import TauCeti.Geometry.Lie.Exponential.Unitary
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.Geometry.Lie.Exponential.Matrix.SkewAdjoint
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Coordinate

/-!
# Matrix exponential lines in the special orthogonal group

This file identifies the real matrices whose exponential lines lie in the matrix special orthogonal
group, as well as the exponential lines in the general-linear coordinate range of `SO(Q)` for any
nondegenerate quadratic form `Q` on `n → 𝕜`. The characterization supplies canonical matrix
coordinates for comparing one-parameter subgroups of a concrete special orthogonal carrier with
skew-adjoint infinitesimal actions.

The orthogonal group is the unitary group of `Matrix n n ℝ`, so the orthogonal statements are the
Banach star algebra results `exp_mem_unitary_of_mem_skewAdjoint` and
`TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint` read at that algebra, translated by
`Matrix.mem_so_iff_mem_skewAdjoint`, while the determinant condition specializes
`Matrix.det_exp_eq_one_of_mem_skewAdjointMatricesLieSubalgebra` at `J = 1`. Specializing to the
polar Gram matrix of a nondegenerate quadratic form `Q` on `n → 𝕜` yields
`QuadraticMap.forall_expUnit_smul_mem_range_specialOrthogonalToGeneralLinear_iff`.

## Main results

* `Matrix.exp_mem_specialOrthogonalGroup_of_mem_so` sends a skew-symmetric matrix to a special
  orthogonal exponential.
* `Matrix.forall_exp_smul_mem_orthogonalGroup_iff_mem_so` characterizes the matrices whose entire
  exponential lines lie in the matrix orthogonal group.
* `Matrix.forall_exp_smul_mem_specialOrthogonalGroup_iff_mem_so` characterizes the matrices whose
  entire exponential lines lie in the matrix special orthogonal group.
* `QuadraticMap.forall_expUnit_smul_mem_range_specialOrthogonalToGeneralLinear_iff`: for a
  nondegenerate quadratic form `Q` on `n → 𝕜`, `t ↦ expUnit (t • A)` stays in the coordinate range
  of `SO(Q)` if and only if `A ∈ skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)`.
-/

public section

open NormedSpace
open scoped Matrix Matrix.Norms.Operator nonZeroDivisors

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance 100] LieRing.ofAssociativeRing
-- Select the matrix topology underlying the operator norm, and continuity of the star for it.
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- The matrix exponential of an element of the real orthogonal Lie algebra is orthogonal. -/
theorem exp_mem_orthogonalGroup_of_mem_so (A : Matrix n n ℝ)
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) :
    exp A ∈ orthogonalGroup n ℝ :=
  -- Over `ℝ` skew-symmetric is skew-adjoint and the orthogonal group is the unitary group.
  exp_mem_unitary_of_mem_skewAdjoint ((mem_so_iff_mem_skewAdjoint A).mp hA)

/-- The exponential of a real skew-symmetric matrix has determinant one. -/
theorem det_exp_eq_one_of_transpose_eq_neg (A : Matrix n n ℝ) (hA : Aᵀ = -A) :
    (exp A).det = 1 :=
  det_exp_eq_one_of_mem_skewAdjointMatricesLieSubalgebra (J := 1) (by simp) A
    ((LieAlgebra.Orthogonal.mem_so n ℝ A).mpr hA)

/-- The exponential of an element of the real orthogonal Lie algebra is special orthogonal. -/
theorem exp_mem_specialOrthogonalGroup_of_mem_so (A : Matrix n n ℝ)
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℝ) :
    exp A ∈ specialOrthogonalGroup n ℝ := by
  rw [mem_specialOrthogonalGroup_iff]
  exact ⟨exp_mem_orthogonalGroup_of_mem_so A hA,
    det_exp_eq_one_of_transpose_eq_neg A ((LieAlgebra.Orthogonal.mem_so n ℝ A).mp hA)⟩

/-- A real matrix generates a one-parameter subgroup of the orthogonal group exactly when it is
skew-symmetric. -/
@[simp]
theorem forall_exp_smul_mem_orthogonalGroup_iff_mem_so (A : Matrix n n ℝ) :
    (∀ t : ℝ, exp (t • A) ∈ orthogonalGroup n ℝ) ↔
      A ∈ LieAlgebra.Orthogonal.so n ℝ :=
  -- This is `TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint` at the algebra
  -- `Matrix n n ℝ`, whose unitary group is the orthogonal group.
  (TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint A).trans
    (mem_so_iff_mem_skewAdjoint A).symm

/-- A real matrix generates a one-parameter subgroup of the special orthogonal group exactly when
it is skew-symmetric. -/
@[simp]
theorem forall_exp_smul_mem_specialOrthogonalGroup_iff_mem_so (A : Matrix n n ℝ) :
    (∀ t : ℝ, exp (t • A) ∈ specialOrthogonalGroup n ℝ) ↔
      A ∈ LieAlgebra.Orthogonal.so n ℝ := by
  constructor
  · intro h
    exact (forall_exp_smul_mem_orthogonalGroup_iff_mem_so A).mp fun t =>
      (mem_specialOrthogonalGroup_iff.mp (h t)).1
  · intro hA t
    exact exp_mem_specialOrthogonalGroup_of_mem_so (t • A)
      ((LieAlgebra.Orthogonal.so n ℝ).smul_mem t hA)

end Matrix

namespace QuadraticMap

variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal
attribute [local instance] NormedAlgebra.toNormedSpace

/-- For a nondegenerate quadratic form `Q` on `n → 𝕜` over a complete normed commutative
`ℝ`-algebra `𝕜`, the real exponential line `t ↦ expUnit (t • A)` lies in the coordinate range of
`SO(Q)` if and only if `A ∈ skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)`. -/
-- Normalize the exponential-line predicate before range membership expands.
@[simp↓]
theorem forall_expUnit_smul_mem_range_specialOrthogonalToGeneralLinear_iff
    (Q : QuadraticForm 𝕜 (n → 𝕜)) (hQ : Q.Nondegenerate) (A : Matrix n n 𝕜) :
    (∀ t : ℝ, TauCeti.expUnit (t • A) ∈ MonoidHom.range Q.specialOrthogonalToGeneralLinear) ↔
      A ∈ skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin) := by
  let _ : Invertible (2 : 𝕜) := by
    simpa only [map_ofNat] using Invertible.map (algebraMap ℝ 𝕜) (2 : ℝ)
  have h2 : IsSMulRegular 𝕜 (2 : 𝕜) := (isUnit_of_invertible (2 : 𝕜)).isRegular.left
  have hJ : (LinearMap.BilinForm.toMatrix' Q.polarBilin).det ∈ 𝕜⁰ :=
    Q.det_toMatrix'_polarBilin_mem_nonZeroDivisors hQ
  simp only [Q.mem_range_specialOrthogonalToGeneralLinear_iff_polarBilin h2, TauCeti.expUnit_coe,
    forall_and,
    Matrix.forall_exp_smul_transpose_mul_mul_eq_iff_mem_skewAdjointMatricesLieSubalgebra]
  exact and_iff_left_of_imp fun hA t ↦
    Matrix.det_exp_eq_one_of_mem_skewAdjointMatricesLieSubalgebra hJ (t • A)
      (((skewAdjointMatricesLieSubalgebra
        (LinearMap.BilinForm.toMatrix' Q.polarBilin)).toSubmodule.restrictScalars ℝ).smul_mem t
        hA)

end QuadraticMap
