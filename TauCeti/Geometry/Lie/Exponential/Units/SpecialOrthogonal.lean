/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.Analysis.Matrix.Exponential.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Coordinate

/-!
# Exponential units in special orthogonal coordinate ranges

For a nondegenerate quadratic form `Q` on `n → 𝕜` over a complete normed commutative
`ℝ`-algebra `𝕜`, this file characterizes when a real exponential line `t ↦ expUnit (t • A)` stays
inside the general-linear coordinate range of `SO(Q)`: this holds if and only if `A` belongs to
`skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)`.

The proof translates unit-range membership into polar Gram-matrix congruence and determinant `1`
(`QuadraticMap.mem_range_specialOrthogonalToGeneralLinear_iff_polarBilin`), and applies the
generic bilinear-form exponential results from `TauCeti.Analysis.Matrix.Exponential.BilinearForm`.

## Main results

* `QuadraticMap.forall_expUnit_smul_mem_range_specialOrthogonalToGeneralLinear_iff`: for a
  nondegenerate quadratic form `Q` on `n → 𝕜`, `t ↦ expUnit (t • A)` stays in the coordinate range
  of `SO(Q)` if and only if `A ∈ skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)`.
-/

public section

open NormedSpace
open scoped Matrix Matrix.Norms.Operator nonZeroDivisors

noncomputable section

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
