/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# The positive block embedding `U(m) → U(m, l)`

For `j : m ⊕ l ≃ n`, the signs `TauCeti.Fock.blockSigns j` on `n` are `+1` on the image of `m`
and `-1` on the image of `l`. The compact group `U(m)` embeds in `U(blockSigns j)` as its positive
block, `k ↦ fromBlocks k 0 0 1` reindexed along `j` (`TauCeti.Fock.posBlockEmb`). The principal
minor of the image of `k` is `det k` on the positive indices
(`TauCeti.Fock.principalMinor_posBlockEmb_pos`) and `1` on the negative ones
(`TauCeti.Fock.principalMinor_posBlockEmb_neg`).

## Provenance

Adapted from `New.Rows.blockSigns`, `New.Rows.posBlockEmb`,
`New.Rows.posBlockEmb_mem_blockDiagAlg`, `New.Rows.principalMinor_posBlockEmb_eq_det`,
`New.Rows.principalMinor_posBlockEmb_eq_one`, `New.Rows.card_neg_blockSigns` and
`New.Rows.continuous_posBlockEmb` (`src/New/Determinant/Exchange/ExplicitMatching.lean`) of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
The source works with the product over the infinite places of a number field; here a single
unitary group is used, and principal minors are taken on finite sets of indices.
-/

public section

open Matrix

namespace TauCeti.Fock

variable {m l n : Type*} [Fintype m] [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq l]
  [DecidableEq n]

/-- The signs on `n` that are `+1` on the image of `m` and `-1` on the image of `l` under
`j : m ⊕ l ≃ n`. -/
abbrev blockSigns (j : m ⊕ l ≃ n) : n → ℤˣ :=
  Sum.elim 1 (-1) ∘ j.symm

omit [Fintype m] [Fintype l] [Fintype n] in
/-- The sign matrix of `blockSigns j` is `fromBlocks 1 0 0 (-1)` reindexed along `j`. -/
theorem signMatrix_blockSigns (j : m ⊕ l ≃ n) :
    signMatrix (blockSigns j) = reindex j j (fromBlocks 1 0 0 (-1)) := by
  ext a b
  obtain ⟨x, rfl⟩ := j.surjective a
  obtain ⟨y, rfl⟩ := j.surjective b
  rcases x with x | x <;> rcases y with y | y <;>
    simp [signMatrix_eq_diagonal, Matrix.diagonal_apply, Matrix.neg_apply,
      Matrix.one_apply, neg_ite]

/-- The positive block embedding of the compact unitary group `U(m)` into the unitary group of
the signs `blockSigns j`: `k ↦ fromBlocks k 0 0 1`, reindexed along `j`. -/
noncomputable def posBlockEmb (j : m ⊕ l ≃ n) :
    unitaryGroup (1 : m → ℤˣ) →* unitaryGroup (blockSigns j) where
  toFun k := unitaryGroupOf.ofMatrix isUnit_signMatrix
    (reindex j j (fromBlocks ((k : GL m ℂ) : Matrix m m ℂ) 0 0 1)) (by
      have hk := mem_unitaryGroupOf_iff.mp k.property
      have h1 : signMatrix (1 : m → ℤˣ) = 1 := by simp [signMatrix_eq_diagonal]
      rw [h1, Matrix.mul_one] at hk
      rw [signMatrix_blockSigns, star_eq_conjTranspose, conjTranspose_reindex,
        ← coe_reindexRingEquiv, ← map_mul, ← map_mul]
      congr 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
      simp [← star_eq_conjTranspose, hk])
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' k k' := Subtype.ext (Units.ext (by
    simp only [unitaryGroupOf.val_ofMatrix, Subgroup.coe_mul, Units.val_mul]
    rw [← coe_reindexRingEquiv, ← map_mul, fromBlocks_multiply]
    simp))

/-- The matrix of `posBlockEmb j k` is `fromBlocks k 0 0 1` reindexed along `j`. -/
@[simp]
theorem val_posBlockEmb (j : m ⊕ l ≃ n) (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockEmb j k : GL n ℂ) : Matrix n n ℂ) =
      reindex j j (fromBlocks ((k : GL m ℂ) : Matrix m m ℂ) 0 0 1) :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The image of `posBlockEmb j` is block diagonal for the signs `blockSigns j`. -/
theorem posBlockEmb_mem_blockDiagonalSubalgebra (j : m ⊕ l ≃ n)
    (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockEmb j k : GL n ℂ) : Matrix n n ℂ) ∈ blockDiagonalSubalgebra (blockSigns j) := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro a b hab
  obtain ⟨x, rfl⟩ := j.surjective a
  obtain ⟨y, rfl⟩ := j.surjective b
  rcases x with x | x <;> rcases y with y | y <;> simp_all

omit [Fintype l] [DecidableEq m] [DecidableEq l] [DecidableEq n] in
/-- The positive indices of `blockSigns j` are the image of `m`. -/
theorem filter_blockSigns_eq_one (j : m ⊕ l ≃ n) :
    ({i | blockSigns j i = 1} : Finset n) =
      Finset.univ.map (Function.Embedding.inl.trans j.toEmbedding) := by
  ext a
  obtain ⟨x, rfl⟩ := j.surjective a
  rcases x with x | x <;> simp

omit [Fintype m] [DecidableEq m] [DecidableEq l] [DecidableEq n] in
/-- The negative indices of `blockSigns j` are the image of `l`. -/
theorem filter_blockSigns_eq_neg_one (j : m ⊕ l ≃ n) :
    ({i | blockSigns j i = -1} : Finset n) =
      Finset.univ.map (Function.Embedding.inr.trans j.toEmbedding) := by
  ext a
  obtain ⟨x, rfl⟩ := j.surjective a
  rcases x with x | x <;> simp [show (1 : ℤˣ) ≠ -1 by decide]

/-- The principal minor of `posBlockEmb j k` on the positive indices is `det k`. -/
theorem principalMinor_posBlockEmb_pos (j : m ⊕ l ≃ n) (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockEmb j k : GL n ℂ) : Matrix n n ℂ).principalMinor {i | blockSigns j i = 1} =
      ((k : GL m ℂ) : Matrix m m ℂ).det := by
  rw [val_posBlockEmb, filter_blockSigns_eq_one, ← principalMinor_submatrix,
    principalMinor_univ]
  congr 1
  ext
  simp

/-- The principal minor of `posBlockEmb j k` on the negative indices is `1`. -/
theorem principalMinor_posBlockEmb_neg (j : m ⊕ l ≃ n) (k : unitaryGroup (1 : m → ℤˣ)) :
    ((posBlockEmb j k : GL n ℂ) : Matrix n n ℂ).principalMinor {i | blockSigns j i = -1} =
      1 := by
  rw [val_posBlockEmb, filter_blockSigns_eq_neg_one, ← principalMinor_submatrix,
    principalMinor_univ, ← det_one (R := ℂ) (n := l)]
  congr 1
  ext
  simp [Matrix.one_apply]

omit [Fintype m] [DecidableEq m] [DecidableEq l] [DecidableEq n] in
/-- The number of negative indices of `blockSigns j` is the cardinality of `l`. -/
theorem card_blockSigns_eq_neg_one (j : m ⊕ l ≃ n) :
    Fintype.card {i // blockSigns j i = -1} = Fintype.card l := by
  rw [Fintype.card_subtype, filter_blockSigns_eq_neg_one, Finset.card_map, Finset.card_univ]

/-- The positive block embedding is continuous. -/
theorem continuous_posBlockEmb (j : m ⊕ l ≃ n) : Continuous (posBlockEmb j) := by
  apply (unitaryGroupOf.isClosedEmbedding_val
    (isUnit_signMatrix (ε := blockSigns j))).isEmbedding.continuous_iff.mpr
  exact (((Units.continuous_val.comp continuous_subtypeVal).matrix_fromBlocks
    (continuous_const (y := (0 : Matrix m l ℂ))) continuous_const
    (continuous_const (y := (1 : Matrix l l ℂ)))).matrix_reindex j j).congr
    fun k ↦ (val_posBlockEmb j k).symm

end TauCeti.Fock
