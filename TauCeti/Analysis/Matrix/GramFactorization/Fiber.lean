/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Unitary matrices preserving a partition of the coordinates

Let `s : n → σ` label the coordinates of `𝕜ⁿ`, for `𝕜 = ℝ` or `ℂ`. Two matrices `X Y` with rows
indexed by `n` differ by a unitary matrix that respects the labels (its entry `(i, j)` vanishes
when `s i ≠ s j`) as soon as, for each label `c`, the rows of `X` and of `Y` labelled `c` have the
same Gram matrix. The unitary matrix is block diagonal: on each label it is the unitary matrix
given by `TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul`.

For the signature matrix `J = diag s` of a sign vector `s : n → ℤˣ`, the unitary matrices that
respect the signs are those of `U(n) ∩ U(J)`, the maximal compact subgroup of the indefinite
unitary group `U(J)`. The rows of either sign of `X` have Gram matrix `(Xᴴ X ± Xᴴ J X) / 2`, so two
matrices with the same Gram matrices for the identity and for `J` differ by an element of
`U(n) ∩ U(J)`. In particular any two isotropic frames for `J` with orthonormal columns do: this is
Witt's theorem in the maximal compact subgroup, the input for the Iwasawa decomposition at the
infinite places in `TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`.

## Main results

* `TauCeti.exists_mem_unitaryGroup_mul_eq_of_conjTranspose_mul_self_submatrix_eq`: equal Gram
  matrices on each label give a unitary matrix respecting the labels and carrying `X` to `Y`.
* `TauCeti.exists_mem_unitaryGroup_commute_diagonal_mul_eq`: equal Gram matrices for the identity
  and for `diag s` give a unitary matrix commuting with `diag s` and carrying `X` to `Y`.
* `TauCeti.exists_mem_subgroupOf_unitaryGroupOf_diagonal_mul_eq`: the same, with the carrying
  matrix in the subgroup `U(n) ∩ U(diag s)` of `U(diag s)`.

## Provenance

This generalizes `New.Space.Splitting.exists_unitary_mul_eq_of_isotropic` in
`src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit 72fead1, Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for orthonormal isotropic
frames and sign vectors, from the signs to arbitrary labels.
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n p σ : Type*} [Fintype n] [DecidableEq n]

/-- **Unitary matrices respecting a labelling.** Let `s : n → σ` label the rows. If for each label
`c` the rows of `X` and of `Y` labelled `c` have the same Gram matrix, then there is a unitary
matrix `U`, with `U i j = 0` whenever `s i ≠ s j`, such that `U * X = Y`. -/
theorem exists_mem_unitaryGroup_mul_eq_of_conjTranspose_mul_self_submatrix_eq [DecidableEq σ]
    (s : n → σ) {X Y : Matrix n p 𝕜}
    (h : ∀ c, (X.submatrix (Subtype.val : {i // s i = c} → n) id)ᴴ *
        X.submatrix (Subtype.val : {i // s i = c} → n) id =
      (Y.submatrix (Subtype.val : {i // s i = c} → n) id)ᴴ *
        Y.submatrix (Subtype.val : {i // s i = c} → n) id) :
    ∃ U ∈ unitaryGroup n 𝕜, (∀ i j, s i ≠ s j → U i j = 0) ∧ U * X = Y := by
  -- On the rows of each label, a unitary matrix carries the rows of `X` to those of `Y`.
  choose g hg using fun c ↦ conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp (h c)
  -- Only the finitely many labels in the range of `s` occur.
  let G (c : Set.range s) : Matrix {i // s i = c.val} {i // s i = c.val} 𝕜 := g c.val
  let e : n ≃ Σ c : Set.range s, {i // s i = c.val} :=
    { toFun i := ⟨⟨s i, i, rfl⟩, i, rfl⟩
      invFun x := x.snd.val
      left_inv _ := rfl
      right_inv x := Sigma.subtype_ext (Subtype.ext x.snd.prop) rfl }
  -- `U` is the block diagonal matrix of these unitary matrices.
  let U : Matrix n n 𝕜 := (blockDiagonal' G).submatrix e e
  refine ⟨U, ?_, fun i j hij ↦ blockDiagonal'_apply_ne G (k := ⟨s i, i, rfl⟩)
    (k' := ⟨s j, j, rfl⟩) ⟨i, rfl⟩ ⟨j, rfl⟩ fun h ↦ hij (congrArg Subtype.val h), ?_⟩
  · have hblock (c : Set.range s) : (G c)ᴴ * G c = 1 :=
      by simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (g c.val).prop
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
      blockDiagonal'_conjTranspose, submatrix_mul_equiv, ← blockDiagonal'_mul]
    simp only [hblock]
    rw [← Pi.one_def, blockDiagonal'_one, submatrix_one_equiv]
  · ext i k
    -- Row `i` of `U * X` is row `i` of the product of the block of label `s i` with the rows of
    -- that label.
    calc (U * X) i k
        = ∑ j : Σ c : Set.range s, {i // s i = c.val},
            blockDiagonal' G ⟨⟨s i, i, rfl⟩, ⟨i, rfl⟩⟩ j * X j.snd k :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = (G ⟨s i, i, rfl⟩ * X.submatrix (Subtype.val : {j // s j = s i} → n) id)
            (⟨i, rfl⟩ : {j // s j = s i}) k := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨s i, i, rfl⟩]
          · simp [Matrix.mul_apply, blockDiagonal'_apply_eq]
          · exact fun c _ hc ↦ by simp [blockDiagonal'_apply_ne G _ _ hc.symm]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
      _ = Y i k := by rw [← hg (s i), submatrix_apply]; rfl

/-- For a sign vector `s`, the rows of sign `c` of `X` have Gram matrix
`(Xᴴ X + c Xᴴ (diag s) X) / 2`. -/
theorem two_smul_conjTranspose_mul_self_submatrix_eq (s : n → ℤˣ) (c : ℤˣ) (X : Matrix n p 𝕜) :
    (2 : 𝕜) • ((X.submatrix (Subtype.val : {i // s i = c} → n) id)ᴴ *
        X.submatrix (Subtype.val : {i // s i = c} → n) id) =
      Xᴴ * X + ((c : ℤ) : 𝕜) • (Xᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * X) := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
    submatrix_apply, id, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_subtype (Finset.univ.filter (s · = c)) (by simp)
    fun i ↦ 2 * (star (X i a) * X i b), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi] <;> ring

/-- **Witt's theorem in `U(n) ∩ U(diag s)`.** For a sign vector `s`, two matrices with the same
Gram matrices for the identity and for `diag s` differ by a unitary matrix commuting with
`diag s`. -/
theorem exists_mem_unitaryGroup_commute_diagonal_mul_eq (s : n → ℤˣ) {X Y : Matrix n p 𝕜}
    (h₁ : Xᴴ * X = Yᴴ * Y)
    (h₂ : Xᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * X =
      Yᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * Y) :
    ∃ U ∈ unitaryGroup n 𝕜, Commute (diagonal fun i ↦ ((s i : ℤ) : 𝕜)) U ∧ U * X = Y := by
  obtain ⟨U, hU, hzero, hUXY⟩ :=
    exists_mem_unitaryGroup_mul_eq_of_conjTranspose_mul_self_submatrix_eq s fun c ↦
      smul_right_injective _ (two_ne_zero (α := 𝕜))
        ((two_smul_conjTranspose_mul_self_submatrix_eq s c X).trans
          ((congrArg₂ _ h₁ (congrArg _ h₂)).trans
            (two_smul_conjTranspose_mul_self_submatrix_eq s c Y).symm))
  refine ⟨U, hU, commute_diagonal_of_apply_eq_zero fun i j hij ↦ hzero i j ?_, hUXY⟩
  rintro hs
  exact hij (by rw [hs])

/-- **Witt's theorem in the maximal compact subgroup of `U(diag s)`.** For a sign vector `s`, two
matrices with the same Gram matrices for the identity and for `diag s` (for instance two isotropic
frames with orthonormal columns) differ by an element of the subgroup `U(n) ∩ U(diag s)` of
`U(diag s)`. With `P` the frames with orthonormal columns and `C` this subgroup, it gives the Witt
hypothesis of `TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`. -/
theorem exists_mem_subgroupOf_unitaryGroupOf_diagonal_mul_eq (s : n → ℤˣ)
    {X Y : Matrix n p 𝕜} (h₁ : Xᴴ * X = Yᴴ * Y)
    (h₂ : Xᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * X =
      Yᴴ * diagonal (fun i ↦ ((s i : ℤ) : 𝕜)) * Y) :
    ∃ κ ∈ (unitarySubgroup (GL n 𝕜)).subgroupOf
        (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : 𝕜))),
      ((κ : GL n 𝕜) : Matrix n n 𝕜) * X = Y := by
  obtain ⟨U, hU, hcomm, hUXY⟩ := exists_mem_unitaryGroup_commute_diagonal_mul_eq s h₁ h₂
  refine ⟨⟨Unitary.toUnits ⟨U, hU⟩, ?_⟩, ?_, hUXY⟩
  · rw [mem_unitaryGroupOf_iff, Unitary.val_toUnits_apply, Matrix.mul_assoc, hcomm.eq,
      ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
  · rw [Subgroup.mem_subgroupOf, mem_unitarySubgroup_iff, mem_unitary_units_iff]
    exact hU

end TauCeti
