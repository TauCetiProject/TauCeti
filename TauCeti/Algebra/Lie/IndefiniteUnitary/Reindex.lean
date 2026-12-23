/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Exchanging the two blocks of `𝔰𝔲(p, q)`

Exchanging the two blocks of indices of `p ⊕ q` turns the Gram matrix `diag(1_p, -1_q)` into the
negative of `diag(1_q, -1_p)`. A Hermitian form and its negative have the same unitary Lie
algebra, so the exchange is an isomorphism `𝔰𝔲(p, q) ≃ 𝔰𝔲(q, p)`.

## Main definitions

* `TauCeti.specialIndefiniteUnitaryLieAlgebraComm`: the isomorphism `𝔰𝔲(p, q) ≃ 𝔰𝔲(q, p)`.

## Main results

* `TauCeti.reindex_sumComm_mem_specialIndefiniteUnitaryLieAlgebra_iff`: a matrix is in `𝔰𝔲(p, q)`
  exactly when the matrix with its blocks exchanged is in `𝔰𝔲(q, p)`.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- A matrix is in `𝔲(p, q)` exactly when the matrix with its two blocks of indices exchanged is in
`𝔲(q, p)`. -/
theorem reindex_sumComm_mem_indefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    reindex (.sumComm p q) (.sumComm p q) X ∈ indefiniteUnitaryLieAlgebra q p ↔
      X ∈ indefiniteUnitaryLieAlgebra p q := by
  simp only [mem_indefiniteUnitaryLieAlgebra_iff_forall, reindex_apply, submatrix_apply,
    Sum.forall, indefiniteDiagonal, diagonal_apply_eq, Equiv.sumComm_symm, Equiv.sumComm_apply,
    Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, mul_one, one_mul, mul_neg, neg_mul,
    neg_neg, neg_eq_iff_eq_neg, forall_and]
  tauto

/-- A matrix is in `𝔰𝔲(p, q)` exactly when the matrix with its two blocks of indices exchanged is
in `𝔰𝔲(q, p)`. -/
theorem reindex_sumComm_mem_specialIndefiniteUnitaryLieAlgebra_iff
    {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    reindex (.sumComm p q) (.sumComm p q) X ∈ specialIndefiniteUnitaryLieAlgebra q p ↔
      X ∈ specialIndefiniteUnitaryLieAlgebra p q := by
  rw [mem_specialIndefiniteUnitaryLieAlgebra_iff, mem_specialIndefiniteUnitaryLieAlgebra_iff,
    reindex_sumComm_mem_indefiniteUnitaryLieAlgebra_iff, trace_reindex_self]

variable (p q) in
/-- The isomorphism `𝔰𝔲(p, q) ≃ 𝔰𝔲(q, p)` exchanging the two blocks of indices. -/
noncomputable def specialIndefiniteUnitaryLieAlgebraComm :
    specialIndefiniteUnitaryLieAlgebra p q ≃ₗ⁅ℝ⁆ specialIndefiniteUnitaryLieAlgebra q p :=
  (reindexAlgEquiv ℝ ℂ (Equiv.sumComm p q)).toLieEquiv.ofSubalgebras _ _ <|
    LieSubalgebra.map_eq_of_mem _
      (fun X hX ↦ by
        rw [AlgEquiv.toLieEquiv_apply, coe_reindexAlgEquiv]
        exact reindex_sumComm_mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr hX)
      fun X hX ↦ by
        rw [AlgEquiv.toLieEquiv_symm_apply, symm_reindexAlgEquiv, coe_reindexAlgEquiv,
          Equiv.sumComm_symm]
        exact reindex_sumComm_mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr hX

/-- The underlying matrix of `specialIndefiniteUnitaryLieAlgebraComm p q X` is that of `X` with its
two blocks of indices exchanged. -/
@[simp]
theorem coe_specialIndefiniteUnitaryLieAlgebraComm_apply
    (X : specialIndefiniteUnitaryLieAlgebra p q) :
    (specialIndefiniteUnitaryLieAlgebraComm p q X : Matrix (q ⊕ p) (q ⊕ p) ℂ) =
      (X : Matrix (p ⊕ q) (p ⊕ q) ℂ).submatrix Sum.swap Sum.swap := by
  rw [specialIndefiniteUnitaryLieAlgebraComm, LieEquiv.ofSubalgebras_apply,
    AlgEquiv.toLieEquiv_apply, coe_reindexAlgEquiv, reindex_apply, Equiv.sumComm_symm]
  simp only [Equiv.sumComm_apply]

/-- The inverse of the exchange of blocks is the exchange of blocks. -/
@[simp]
theorem specialIndefiniteUnitaryLieAlgebraComm_symm :
    (specialIndefiniteUnitaryLieAlgebraComm p q).symm =
      specialIndefiniteUnitaryLieAlgebraComm q p := by
  ext X : 2
  rw [specialIndefiniteUnitaryLieAlgebraComm, specialIndefiniteUnitaryLieAlgebraComm,
    LieEquiv.ofSubalgebras_symm_apply, LieEquiv.ofSubalgebras_apply,
    AlgEquiv.toLieEquiv_symm_apply, AlgEquiv.toLieEquiv_apply, symm_reindexAlgEquiv,
    Equiv.sumComm_symm]

end TauCeti
