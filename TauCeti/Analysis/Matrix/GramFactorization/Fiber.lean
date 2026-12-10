/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Unitary matrices preserving a partition of the coordinates

Let `s : n → σ` label the coordinates of `𝕜ⁿ`, for `𝕜 = ℝ` or `ℂ`. For a matrix `X` with rows
indexed by `n` and a label `c`, restrict `X` to the rows labelled `c` and take the Gram matrix of
the columns of the restriction. If these Gram matrices agree for `X` and `Y` at every label, then
`X` and `Y` differ by a unitary matrix that respects the labels: its entry `(i, j)` vanishes when
`s i ≠ s j`. The unitary matrix is block diagonal; on each label it is the unitary matrix given by
`TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul`.

The case of a sign vector, Witt's theorem in the maximal compact subgroup of an indefinite
unitary group, is in `TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Witt`.

## Main results

* `TauCeti.exists_mem_unitaryGroup_apply_eq_zero_and_mul_eq_of_conjTranspose_submatrix_mul_self_eq`:
  equal Gram matrices of the restrictions to each label give a unitary matrix respecting the
  labels and carrying `X` to `Y`.

## Provenance

This generalizes `New.Space.Splitting.exists_unitary_mul_eq_of_isotropic` in
`src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit 72fead1, Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for orthonormal isotropic
frames and sign vectors, from the signs to arbitrary labels.
-/

public section

open Matrix

namespace TauCeti

/-- The Gram matrix of a set of rows depends only on the set, not on its defining predicate. -/
theorem conjTranspose_submatrix_mul_submatrix_eq_of_iff {α n p : Type*}
    [NonUnitalNonAssocSemiring α] [Star α] {q r : n → Prop} [Fintype {i // q i}]
    [Fintype {i // r i}] (Z : Matrix n p α) (h : ∀ i, q i ↔ r i) :
    (Z.submatrix (Subtype.val : {i // q i} → n) id)ᴴ * Z.submatrix Subtype.val id =
      (Z.submatrix (Subtype.val : {i // r i} → n) id)ᴴ * Z.submatrix Subtype.val id := by
  let e : {i // q i} ≃ {i // r i} := Equiv.subtypeEquivRight h
  calc _ = (Z.submatrix (Subtype.val : {i // r i} → n) id)ᴴ.submatrix id e *
        (Z.submatrix (Subtype.val : {i // r i} → n) id).submatrix e id := rfl
    _ = _ := by rw [submatrix_mul_equiv, submatrix_id_id]

variable {𝕜 : Type*} [RCLike 𝕜] {n p σ : Type*} [Fintype n] [DecidableEq n]

/-- **Unitary matrices respecting a labelling.** Let `s : n → σ` label the rows. If for each label
`c` the restrictions of `X` and of `Y` to the rows labelled `c` have the same Gram matrix, then
there is a unitary matrix `U`, with `U i j = 0` whenever `s i ≠ s j`, such that `U * X = Y`. -/
theorem exists_mem_unitaryGroup_apply_eq_zero_and_mul_eq_of_conjTranspose_submatrix_mul_self_eq
    (s : n → σ) [∀ c, DecidablePred fun i : n ↦ s i = c] {X Y : Matrix n p 𝕜}
    (h : ∀ c, (X.submatrix (Subtype.val : {i // s i = c} → n) id)ᴴ *
        X.submatrix (Subtype.val : {i // s i = c} → n) id =
      (Y.submatrix (Subtype.val : {i // s i = c} → n) id)ᴴ *
        Y.submatrix (Subtype.val : {i // s i = c} → n) id) :
    ∃ U ∈ unitaryGroup n 𝕜, (∀ i j, s i ≠ s j → U i j = 0) ∧ U * X = Y := by
  classical
  let : Fintype (Set.range s) := Fintype.ofFinite _
  -- Work with the labels in the range of `s`, through `b = Set.rangeFactorization s`.
  obtain ⟨b, hb⟩ : ∃ b : n → Set.range s, ∀ c i, b i = c ↔ s i = c.val :=
    ⟨Set.rangeFactorization s, fun _ _ ↦ Subtype.ext_iff⟩
  -- The fibres of `b` are those of `s`, so the hypothesis holds on them.
  have h' (c : Set.range s) : (X.submatrix (Subtype.val : {i // b i = c} → n) id)ᴴ *
      X.submatrix (Subtype.val : {i // b i = c} → n) id =
        (Y.submatrix (Subtype.val : {i // b i = c} → n) id)ᴴ *
          Y.submatrix (Subtype.val : {i // b i = c} → n) id := by
    rw [conjTranspose_submatrix_mul_submatrix_eq_of_iff X (hb c),
      conjTranspose_submatrix_mul_submatrix_eq_of_iff Y (hb c)]
    exact h c.val
  -- On the rows of each label, a unitary matrix carries the rows of `X` to those of `Y`.
  choose g hg using fun c ↦ conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp (h' c)
  let G (c : Set.range s) : Matrix {i // b i = c} {i // b i = c} 𝕜 := g c
  -- `U` is the block diagonal matrix of these unitary matrices.
  let U : Matrix n n 𝕜 :=
    (blockDiagonal' G).submatrix (Equiv.sigmaFiberEquiv b).symm (Equiv.sigmaFiberEquiv b).symm
  have hzero (i j : n) (hij : b i ≠ b j) : U i j = 0 := by
    simp only [U, submatrix_apply]
    refine blockDiagonal'_apply_ne G _ _ ?_
    exact hij
  refine ⟨U, submatrix_equiv_mem_unitary.mpr ?_,
    fun i j hij ↦ hzero i j fun h ↦ hij (((hb _ i).1 h).trans ((hb _ j).1 rfl).symm), ?_⟩
  · have hblock : (fun c ↦ (G c)ᴴ) * G = 1 :=
      (Unitary.mem_iff.mp (Pi.mem_unitary_iff.mpr fun c : Set.range s ↦ (g c).prop)).1
    refine mem_unitaryGroup_iff'.mpr ?_
    rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose]
    simpa only [blockDiagonal'RingHom_apply, map_mul, map_one] using
      congrArg (blockDiagonal'RingHom _ 𝕜) hblock
  · ext i k
    -- Row `i` of `U * X` only involves the rows of label `b i`, where `U` is the block `G (b i)`.
    have hfiber : U.submatrix (Subtype.val : {j // b j = b i} → n) Subtype.val = G (b i) :=
      toSquareBlock_reindex_blockDiagonal' G (b i)
    calc (U * X) i k
        = ((U * X).submatrix (Subtype.val : {j // b j = b i} → n) id) ⟨i, rfl⟩ k := by
          rw [submatrix_apply, id]
      _ = (G (b i) * X.submatrix (Subtype.val : {j // b j = b i} → n) id) ⟨i, rfl⟩ k := by
          rw [submatrix_val_mul_of_forall U X id fun a c ha hc ↦ hzero a c (ha.trans_ne
            (Ne.symm hc)), hfiber]
      _ = Y i k := by rw [← hg (b i), submatrix_apply, id]

end TauCeti
