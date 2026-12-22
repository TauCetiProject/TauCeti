/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.Algebra.Module.FiniteDimension.ToMatrix

/-!
# Real-linear maps of `ℂ` as matrices indexed by `Fin 1 ⊕ Fin 1`

`TauCeti.basisOneISum` is the basis `(1, i)` of `ℂ` over `ℝ` (`Complex.basisOneI`), reindexed by
`finSumFinEquiv` to `Fin 1 ⊕ Fin 1` (`TauCeti.basisOneISum_inl`, `TauCeti.basisOneISum_inr`), the
index type of symplectic `2 × 2` matrices. Read in this basis by
`ContinuousLinearMap.toMatrixCLE TauCeti.basisOneISum`, a real-linear map `f` of `ℂ` is a matrix
whose reindexing to `Fin 2` is the matrix of `f` in the basis `(1, i)`
(`ContinuousLinearMap.reindex_toMatrixCLM_basisOneISum`). Conversely, a matrix `M` whose
reindexing to `Fin 2` is the matrix of `f` in the basis `(1, i)` is read back as `f`
(`ContinuousLinearMap.toMatrixCLE_basisOneISum_symm_eq_of_reindex_eq`).
-/

public section

open Complex Matrix

namespace TauCeti

/-- The basis `(1, i)` of `ℂ` over `ℝ`, indexed by `Fin 1 ⊕ Fin 1` through `finSumFinEquiv`. -/
noncomputable def basisOneISum : Module.Basis (Fin 1 ⊕ Fin 1) ℝ ℂ :=
  basisOneI.reindex (finSumFinEquiv (m := 1) (n := 1)).symm

/-- The vectors of `TauCeti.basisOneISum` are those of `Complex.basisOneI`, reindexed by
`finSumFinEquiv`. -/
theorem basisOneISum_apply (i : Fin 1 ⊕ Fin 1) : basisOneISum i = basisOneI (finSumFinEquiv i) := by
  rw [basisOneISum, Module.Basis.reindex_apply, Equiv.symm_symm]

/-- The coordinates in `TauCeti.basisOneISum` are those in `Complex.basisOneI`, reindexed by
`finSumFinEquiv`. -/
theorem basisOneISum_repr (z : ℂ) (i : Fin 1 ⊕ Fin 1) :
    basisOneISum.repr z i = basisOneI.repr z (finSumFinEquiv i) := by
  rw [basisOneISum, Module.Basis.repr_reindex_apply, Equiv.symm_symm]

/-- The first vector of `TauCeti.basisOneISum` is `1`. -/
@[simp]
theorem basisOneISum_inl : basisOneISum (Sum.inl 0) = 1 := by
  rw [basisOneISum_apply, coe_basisOneI]
  rfl

/-- The second vector of `TauCeti.basisOneISum` is `i`. -/
@[simp]
theorem basisOneISum_inr : basisOneISum (Sum.inr 0) = I := by
  rw [basisOneISum_apply, coe_basisOneI]
  rfl

end TauCeti

namespace ContinuousLinearMap

/-- Reindexed to `Fin 2`, the matrix of `f` in the basis `(1, i)` indexed by `Fin 1 ⊕ Fin 1` is
the matrix of `f` in the basis `(1, i)`. -/
theorem reindex_toMatrixCLM_basisOneISum (f : ℂ →L[ℝ] ℂ) :
    reindex finSumFinEquiv finSumFinEquiv (toMatrixCLM TauCeti.basisOneISum f) =
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ) := by
  ext i j
  rw [reindex_apply, submatrix_apply, toMatrixCLM_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, TauCeti.basisOneISum_apply, TauCeti.basisOneISum_repr,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A matrix indexed by `Fin 1 ⊕ Fin 1` whose reindexing to `Fin 2` is the matrix of `f` in the
basis `(1, i)` is read back as `f` in the basis `(1, i)` indexed by `Fin 1 ⊕ Fin 1`. -/
theorem toMatrixCLE_basisOneISum_symm_eq_of_reindex_eq
    {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} {f : ℂ →L[ℝ] ℂ}
    (h : reindex finSumFinEquiv finSumFinEquiv M =
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ)) :
    (toMatrixCLE TauCeti.basisOneISum).symm M = f := by
  rw [← f.reindex_toMatrixCLM_basisOneISum, (reindex _ _).injective.eq_iff] at h
  rw [h, toMatrixCLE_symm_toMatrixCLM]

/-- The matrix in the basis `(1, i)` of the map read from a matrix `M` indexed by
`Fin 1 ⊕ Fin 1` is `M`, reindexed to `Fin 2`. -/
theorem toMatrix_toMatrixCLE_basisOneISum_symm (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    LinearMap.toMatrix basisOneI basisOneI
        (((toMatrixCLE TauCeti.basisOneISum).symm M : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      reindex finSumFinEquiv finSumFinEquiv M := by
  rw [← reindex_toMatrixCLM_basisOneISum, toMatrixCLM_toMatrixCLE_symm]

end ContinuousLinearMap
