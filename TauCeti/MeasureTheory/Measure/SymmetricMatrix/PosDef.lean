/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.PosDef.Measurable
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive-definite real symmetric matrices

This file packages the cone as the subtype `TauCeti.PosDefMatrix` used by the Wishart and
Cholesky APIs and defines reindexing by permutations. For the cone as a set and its closure,
see `TauCeti.SelfAdjointMatrix.posCone` and `TauCeti.SelfAdjointMatrix.closure_posCone` in
`TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic`. Openness and measurability follow from
`Matrix.isOpen_setOfPred_posDef_selfAdjoint_submodule` and
`Matrix.measurableSet_setOf_posDef_selfAdjoint`.
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

/-- The cone of positive-definite real symmetric matrices of size `p`. -/
abbrev PosDefMatrix (p : ℕ) :=
  {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) //
    (A : Matrix (Fin p) (Fin p) ℝ).PosDef}

/-- The positive definite matrix `A` with rows and columns renumbered by the permutation `σ`:
the matrix `A.submatrix σ.symm σ.symm`, whose entry at `(σ i, σ j)` is `A i j`. -/
def PosDefMatrix.reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : PosDefMatrix n) : PosDefMatrix n :=
  ⟨⟨(A.val : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm σ.symm,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (A.property.isHermitian.submatrix _)⟩,
    A.property.submatrix σ.symm.injective⟩

/-- The matrix underlying `A.reindex σ` is `A.submatrix σ.symm σ.symm`. -/
@[simp]
theorem PosDefMatrix.coe_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : PosDefMatrix n) :
    ((A.reindex σ).val : Matrix (Fin n) (Fin n) ℝ) =
      (A.val : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm σ.symm :=
  (rfl)

end TauCeti
