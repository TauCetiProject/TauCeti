/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Polynomial.Module.AEval

/-!
# Polynomial evaluation modules of square matrices

A square matrix `M` over a commutative semiring `R` makes the space of column vectors an
`R[X]`-module `Module.AEval' (Matrix.toLin' M)`, on which `X` acts by `M`. Two matrices are
conjugate exactly when these modules are isomorphic
(`TauCeti.isConj_matrix_iff_nonempty_linearEquiv`). This file also describes the module for matrices
built from others:

* `Matrix.reindexAEvalEquiv`: reindexing the rows and columns of `M` by one bijection does not
  change the module;
* `Matrix.blockDiagonal'AEvalEquiv`: the module of a block diagonal matrix is the product of the
  modules of its blocks.
-/

public section

open Module Polynomial

/-- Two square matrices over a commutative semiring `R` are conjugate if and only if the
`R[X]`-modules on which `X` acts by these matrices are isomorphic. -/
theorem TauCeti.isConj_matrix_iff_nonempty_linearEquiv {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι R} :
    IsConj A B ↔ Nonempty (AEval' (Matrix.toLin' A) ≃ₗ[R[X]] AEval' (Matrix.toLin' B)) := by
  rw [AEval'.nonempty_linearEquiv_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).toMonoidHom.map_isConj h
    exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u, LinearMap.congr_fun hu.eq⟩
  · rintro ⟨e, he⟩
    have hu : IsConj (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B) :=
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext he⟩
    simpa using (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).symm.toMonoidHom.map_isConj hu

namespace Matrix

variable {R : Type*} [CommSemiring R]

/-- Reindexing the rows and the columns of a square matrix `M` by one bijection `σ` does not change
the `R[X]`-module on which `X` acts by `M`: relabelling the coordinates is an isomorphism. -/
noncomputable def reindexAEvalEquiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m m R) (σ : m ≃ n) :
    AEval' (toLin' (reindex σ σ M)) ≃ₗ[R[X]] AEval' (toLin' M) :=
  (AEval'.linearEquivEquivIntertwining _ _).symm ⟨LinearEquiv.funCongrLeft R R σ, fun v ↦ by
    ext i
    simp [submatrix_mulVec_equiv, LinearMap.funLeft]⟩

-- Not `@[simp]`: `simp` rewrites `toLin' M` to `M.mulVecLin` inside the left-hand side.
/-- `Matrix.reindexAEvalEquiv` relabels the coordinates of a vector. -/
theorem reindexAEvalEquiv_of {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m m R) (σ : m ≃ n) (v : n → R) :
    reindexAEvalEquiv M σ (AEval'.of _ v) = AEval'.of _ (v ∘ σ) := by
  rw [reindexAEvalEquiv, AEval'.linearEquivEquivIntertwining_symm_apply_of]
  exact congrArg _ (funext fun i ↦ LinearMap.funLeft_apply R R σ v i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

/-- The `R[X]`-module on which `X` acts by a block diagonal matrix is the product of the modules on
which `X` acts by the blocks. -/
noncomputable def blockDiagonal'AEvalEquiv (M : ∀ i, Matrix (m i) (m i) R) :
    AEval' (toLin' (blockDiagonal' M)) ≃ₗ[R[X]] ∀ i, AEval' (toLin' (M i)) :=
  LinearEquiv.ofAEval _ (LinearEquiv.piCurry R (fun i (_ : m i) ↦ R) ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦ AEval'.of (toLin' (M i))) fun v ↦ by
    ext i
    rw [Pi.smul_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.piCongrRight_apply, LinearEquiv.piCongrRight_apply, AEval'.X_smul_of]
    congr 1
    ext j
    simp [mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply, Sigma.curry]

-- Not `@[simp]`: `simp` rewrites `toLin' M` to `M.mulVecLin` inside the left-hand side.
/-- `Matrix.blockDiagonal'AEvalEquiv` cuts a vector into its blocks. -/
theorem blockDiagonal'AEvalEquiv_of (M : ∀ i, Matrix (m i) (m i) R) (v : (Σ i, m i) → R) (i : ι) :
    blockDiagonal'AEvalEquiv M (AEval'.of _ v) i = AEval'.of _ fun j ↦ v ⟨i, j⟩ := by
  rw [blockDiagonal'AEvalEquiv, LinearEquiv.ofAEval_of, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, LinearEquiv.piCurry_apply]
  congr 1

end Matrix
