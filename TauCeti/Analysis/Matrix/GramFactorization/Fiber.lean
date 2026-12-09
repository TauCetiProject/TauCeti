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

/-- `Equiv.sigmaSubtypeFiberEquiv` sends a point of the fibre over `c` to its underlying point. -/
private theorem sigmaSubtypeFiberEquiv_apply {α β : Type*} (f : α → β) (q : β → Prop)
    (h : ∀ x, q (f x)) (c : Subtype q) (i : {x // f x = c.val}) :
    Equiv.sigmaSubtypeFiberEquiv f q h ⟨c, i⟩ = i.val :=
  rfl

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
  let : DecidableEq (Set.range s) := Classical.decEq _
  let : Fintype (Set.range s) := Fintype.ofFinite _
  -- On the rows of each label, a unitary matrix carries the rows of `X` to those of `Y`.
  choose g hg using fun c ↦ conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp (h c)
  -- Only the finitely many labels in the range of `s` occur.
  let G (c : Set.range s) : Matrix {i // s i = c.val} {i // s i = c.val} 𝕜 := g c.val
  let e : n ≃ Σ c : Set.range s, {i // s i = c.val} :=
    (Equiv.sigmaSubtypeFiberEquiv s (· ∈ Set.range s) fun i ↦ Set.mem_range_self i).symm
  have hproj (c : Set.range s) (i : {i // s i = c.val}) : e.symm ⟨c, i⟩ = i.val := by
    rw [Equiv.symm_symm, sigmaSubtypeFiberEquiv_apply]
  have he (c : Set.range s) (i : {i // s i = c.val}) : e i.val = ⟨c, i⟩ :=
    e.eq_symm_apply.mp (hproj c i).symm
  have he' (i : n) : e i = ⟨⟨s i, i, rfl⟩, ⟨i, rfl⟩⟩ := he ⟨s i, i, rfl⟩ ⟨i, rfl⟩
  -- `U` is the block diagonal matrix of these unitary matrices.
  let U : Matrix n n 𝕜 := (blockDiagonal' G).submatrix e e
  have hzero (i j : n) (hij : s i ≠ s j) : U i j = 0 := by
    simp only [U, submatrix_apply]
    rw [he', he']
    exact blockDiagonal'_apply_ne G _ _ fun h ↦ hij (congrArg Subtype.val h)
  refine ⟨U, submatrix_equiv_mem_unitary.mpr ?_, hzero, ?_⟩
  · have hblock : (fun c ↦ (G c)ᴴ) * G = 1 :=
      (Unitary.mem_iff.mp (Pi.mem_unitary_iff.mpr fun c : Set.range s ↦ (g c.val).prop)).1
    refine mem_unitaryGroup_iff'.mpr ?_
    rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose]
    simpa only [blockDiagonal'RingHom_apply, map_mul, map_one] using
      congrArg (blockDiagonal'RingHom _ 𝕜) hblock
  · ext i k
    -- Row `i` of `U * X` only involves the rows of label `s i`, where `U` is the block `G (s i)`.
    have hfiber :
        U.submatrix (Subtype.val : {j // s j = s i} → n) Subtype.val = G ⟨s i, i, rfl⟩ := by
      ext a b
      simp only [U, submatrix_apply]
      rw [he ⟨s i, i, rfl⟩ a, he ⟨s i, i, rfl⟩ b, blockDiagonal'_apply_eq]
    calc (U * X) i k
        = ((U * X).submatrix (Subtype.val : {j // s j = s i} → n) id) ⟨i, rfl⟩ k := by
          rw [submatrix_apply, id]
      _ = (G ⟨s i, i, rfl⟩ * X.submatrix (Subtype.val : {j // s j = s i} → n) id) ⟨i, rfl⟩ k := by
          rw [submatrix_val_mul_of_forall U X id fun a b ha hb ↦ hzero a b (ha.trans_ne
            (Ne.symm hb)), hfiber]
      _ = Y i k := by rw [← hg (s i), submatrix_apply, id]

end TauCeti
