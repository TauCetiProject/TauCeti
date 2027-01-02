/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.IndefiniteUnitary
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected

/-!
# Exponential factorization in the complex indefinite unitary group

Polar decomposition gives a block-diagonal unitary factor and a positive definite factor.
Both are exponentials of elements of the indefinite unitary Lie algebra.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.exists_eq_mul_and_val_eq_exp`: every element of
  `U(p, q)` factors as a product of two exponentials of elements of `𝔲(p, q)`.
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

namespace TauCeti.Matrix.indefiniteUnitaryGroup

/-- Every complex indefinite unitary matrix is a product of two exponentials of elements of
its indefinite unitary Lie algebra. -/
theorem exists_eq_mul_and_val_eq_exp (g : indefiniteUnitaryGroup p q ℂ) :
    ∃ k e : indefiniteUnitaryGroup p q ℂ, ∃ L ∈ indefiniteUnitaryLieAlgebra p q,
      ∃ X ∈ indefiniteUnitaryLieAlgebra p q,
        g = k * e ∧
          ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp L ∧
          ((e : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp X := by
  obtain ⟨⟨⟨u, v⟩, ⟨X, hXanti⟩⟩, hgx, -⟩ :=
    indefiniteUnitaryGroup.existsUnique_fromBlocksHom_mul_exp g
  dsimp only at hgx
  obtain ⟨L₁, hL₁, he₁, -⟩ :=
    Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup u.property
  obtain ⟨L₂, hL₂, he₂, -⟩ :=
    Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup v.property
  let L : Matrix (p ⊕ q) (p ⊕ q) ℂ := fromBlocks L₁ 0 0 L₂
  have hL : L ∈ indefiniteUnitaryLieAlgebra p q := by
    rw [mem_indefiniteUnitaryLieAlgebra_iff, indefiniteDiagonal_eq_fromBlocks]
    simp [L, fromBlocks_conjTranspose, fromBlocks_multiply, hL₁, hL₂,
      fromBlocks_neg]
  let k : indefiniteUnitaryGroup p q ℂ := indefiniteUnitaryGroup.fromBlocksHom p q ℂ (u, v)
  have hk : ((k : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) = NormedSpace.exp L := by
    rw [indefiniteUnitaryGroup.val_fromBlocksHom]
    simp only [L, Matrix.exp_fromBlocks_diagonal, he₁, he₂]
  have hXh : ((X : Matrix (p ⊕ q) (p ⊕ q) ℂ))ᴴ = X :=
    isHermitian_iff_isSelfAdjoint.mpr X.property
  have hXm : (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) ∈ indefiniteUnitaryLieAlgebra p q := by
    rw [mem_indefiniteUnitaryLieAlgebra_iff, hXh]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hXanti)
  let e : indefiniteUnitaryGroup p q ℂ := expU ⟨X, indefiniteUnitaryLieAlgebra_def p q ▸ hXm⟩
  have he : ((e : GL (p ⊕ q) ℂ) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      NormedSpace.exp (X : Matrix (p ⊕ q) (p ⊕ q) ℂ) := coe_expU _
  have hprod : g = k * e := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, he]
    exact hgx
  exact ⟨k, e, L, hL, X, hXm, hprod, hk, he⟩

end TauCeti.Matrix.indefiniteUnitaryGroup
