/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum

/-!
# The positive block homomorphism `U(m) → U(m, l)`

`TauCeti.Fock.posBlockHom j : U(m) →* U(blockSigns j)`, for `j : m ⊕ l ≃ n`, is `k ↦ diag(k, 1)`
reindexed along `j`. Its image has principal minor `det k` on the positive indices (the image of
`m`) and `1` on the negative ones (the image of `l`).

## Provenance

Adapted from `New.Rows.blockSigns`, `New.Rows.posBlockEmb`,
`New.Rows.posBlockEmb_mem_blockDiagAlg`, `New.Rows.principalMinor_posBlockEmb_eq_det`,
`New.Rows.principalMinor_posBlockEmb_eq_one`, `New.Rows.card_neg_blockSigns` and
`New.Rows.continuous_posBlockEmb` (`src/New/Determinant/Exchange/ExplicitMatching.lean`) of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), for
one unitary group instead of a product over the infinite places.
-/

public section

open Matrix

namespace TauCeti.Fock

variable {m l n : Type*} [Fintype m] [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq l]
  [DecidableEq n]

/-- The signs on `n` that are `+1` on the image of `m` and `-1` on that of `l` under `j`. -/
abbrev blockSigns (j : m ⊕ l ≃ n) : n → ℤˣ :=
  Sum.elim 1 (-1) ∘ j.symm

omit [Fintype m] [Fintype l] [Fintype n] in
/-- The sign matrix of `blockSigns j` is `fromBlocks 1 0 0 (-1)` reindexed along `j`. -/
theorem signMatrix_blockSigns (j : m ⊕ l ≃ n) :
    signMatrix (blockSigns j) = reindex j j (fromBlocks 1 0 0 (-1)) := by
  ext a b
  rcases j.surjective a with ⟨x | x, rfl⟩ <;> rcases j.surjective b with ⟨y | y, rfl⟩ <;>
    simp [signMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.neg_apply,
      Matrix.one_apply, neg_ite]

/-- The positive block homomorphism from the unitary group `U(m)` into the unitary group of the
signs `blockSigns j`: `k ↦ fromBlocks k 0 0 1`, reindexed along `j`. -/
noncomputable def posBlockHom (j : m ⊕ l ≃ n) :
    unitaryGroup (1 : m → ℤˣ) →* unitaryGroup (blockSigns j) :=
  MonoidHom.codRestrict ((j.reindexGL ℂ : GL (m ⊕ l) ℂ →* GL n ℂ).comp ((Subgroup.subtype _).comp
    (unitaryGroupOf.fromBlocksInl (signMatrix (1 : m → ℤˣ)) (-1 : Matrix l l ℂ)))) _ fun k ↦ by
    convert Equiv.reindexGL_mem_unitaryGroupOf_iff.2
      (unitaryGroupOf.fromBlocksInl _ (-1 : Matrix l l ℂ) k).property using 2
    · rw [signMatrix_blockSigns, signMatrix_one]
    -- The composite applied to `k` unfolds definitionally to the reindexed block matrix.
    · rfl

/-- The matrix of `posBlockHom j k` is `fromBlocks k 0 0 1` reindexed along `j`. -/
@[simp]
theorem val_posBlockHom (j : m ⊕ l ≃ n) (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockHom j k : GL n ℂ) : Matrix n n ℂ) =
      reindex j j (fromBlocks ((k : GL m ℂ) : Matrix m m ℂ) 0 0 1) := by
  simp [posBlockHom]

/-- The image of `posBlockHom j` is block diagonal for the signs `blockSigns j`. -/
theorem posBlockHom_mem_blockDiagonalSubalgebra (j : m ⊕ l ≃ n)
    (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockHom j k : GL n ℂ) : Matrix n n ℂ) ∈ blockDiagonalSubalgebra (blockSigns j) := by
  rw [mem_blockDiagonalSubalgebra, val_posBlockHom, signMatrix_blockSigns, Commute, SemiconjBy,
    ← coe_reindexRingEquiv, ← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply]
  simp

omit [Fintype l] [DecidableEq m] [DecidableEq l] [DecidableEq n] in
/-- The positive indices of `blockSigns j` are the image of `m`. -/
theorem filter_blockSigns_eq_one (j : m ⊕ l ≃ n) :
    ({i | blockSigns j i = 1} : Finset n) =
      Finset.univ.map (Function.Embedding.inl.trans j.toEmbedding) := by
  ext a
  rcases j.surjective a with ⟨x | x, rfl⟩ <;> simp

omit [Fintype m] [DecidableEq m] [DecidableEq l] [DecidableEq n] in
/-- The negative indices of `blockSigns j` are the image of `l`. -/
theorem filter_blockSigns_eq_neg_one (j : m ⊕ l ≃ n) :
    ({i | blockSigns j i = -1} : Finset n) =
      Finset.univ.map (Function.Embedding.inr.trans j.toEmbedding) := by
  ext a
  rcases j.surjective a with ⟨x | x, rfl⟩ <;> simp [show (1 : ℤˣ) ≠ -1 by decide]

/-- The principal minor of `posBlockHom j k` on the positive indices is `det k`. -/
theorem principalMinor_posBlockHom_eq_det (j : m ⊕ l ≃ n) (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockHom j k : GL n ℂ) : Matrix n n ℂ).principalMinor {i | blockSigns j i = 1} =
      ((k : GL m ℂ) : Matrix m m ℂ).det := by
  rw [val_posBlockHom, filter_blockSigns_eq_one, principalMinor_reindex_fromBlocks_inl]

/-- The principal minor of `posBlockHom j k` on the negative indices is `1`. -/
theorem principalMinor_posBlockHom_eq_one (j : m ⊕ l ≃ n) (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockHom j k : GL n ℂ) : Matrix n n ℂ).principalMinor {i | blockSigns j i = -1} =
      1 := by
  rw [val_posBlockHom, filter_blockSigns_eq_neg_one, principalMinor_reindex_fromBlocks_inr,
    det_one]

omit [Fintype m] [DecidableEq m] [DecidableEq l] [DecidableEq n] in
/-- The number of negative indices of `blockSigns j` is the cardinality of `l`. -/
theorem card_subtype_blockSigns_eq_neg_one (j : m ⊕ l ≃ n) :
    Fintype.card {i // blockSigns j i = -1} = Fintype.card l := by
  rw [Fintype.card_subtype, filter_blockSigns_eq_neg_one, Finset.card_map, Finset.card_univ]

/-- The positive block homomorphism is continuous. -/
theorem continuous_posBlockHom (j : m ⊕ l ≃ n) : Continuous (posBlockHom j) := by
  apply (unitaryGroupOf.isClosedEmbedding_val
    (isUnit_signMatrix (ε := blockSigns j))).isEmbedding.continuous_iff.mpr
  exact (((Units.continuous_val.comp continuous_subtypeVal).matrix_fromBlocks
    (continuous_const (y := (0 : Matrix m l ℂ))) continuous_const
    (continuous_const (y := (1 : Matrix l l ℂ)))).matrix_reindex j j).congr
    fun k ↦ (val_posBlockHom j k).symm

end TauCeti.Fock
