/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.GaussianElimination
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Sylvester’s criterion

## Main results

* `Matrix.posDef_iff_forall_det_leadingMinor_pos`: a Hermitian matrix over a star-ordered
  field is positive definite exactly when all its leading principal minors are positive.
* `Matrix.PosDef.gaussPivot_pos`: elimination without pivoting on a positive-definite matrix
  over a star-ordered field has positive pivots.
* `Matrix.posDef_iff_forall_gaussPivot_pos`: conversely, a Hermitian matrix over a star-ordered
  field is positive definite exactly when all these pivots are positive.
* `Matrix.PosDef.posDef_iff_det_pos_of_toBlocks₁₁`: a Hermitian matrix with a positive definite
  leading block and at most one additional row and column is positive definite exactly when
  its determinant is positive.
* `Matrix.posDef_iff_forall_principalMinor_pos`: a Hermitian matrix over a star-ordered field is
  positive definite exactly when its principal minor on every finite set of indices is positive.

## References

* Jun Lu, *Numerical Matrix Decomposition*, arXiv:2107.02579, v7 (December 2024),
  Theorem 3.17, p. 77.
-/

public section

namespace Matrix

/-- A Hermitian matrix `T` obtained by bordering a positive definite leading block by
at most one row and column is positive definite exactly when its determinant is positive. -/
theorem PosDef.posDef_iff_det_pos_of_toBlocks₁₁ {𝕜 m l : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Subsingleton l] {T : Matrix (m ⊕ l) (m ⊕ l) 𝕜}
    (hA : T.toBlocks₁₁.PosDef) (hT : T.IsHermitian) : T.PosDef ↔ 0 < T.det := by
  let A := T.toBlocks₁₁
  let B := T.toBlocks₁₂
  let D := T.toBlocks₂₂
  have hTeq : fromBlocks A B Bᴴ D = T := by
    rw [← fromBlocks_toBlocks T] at hT
    have hBC : Bᴴ = T.toBlocks₂₁ := (isHermitian_fromBlocks_iff.mp hT).2.1
    calc
      fromBlocks A B Bᴴ D = fromBlocks A B T.toBlocks₂₁ D := congrArg (fromBlocks A B · D) hBC
      _ = T := fromBlocks_toBlocks T
  rw [← hTeq]
  have := StarOrderedRing.posMulReflectLT 𝕜
  refine ⟨PosDef.det_pos, fun hdet ↦ ?_⟩
  let _ := hA.isUnit.invertible
  let S := D - Bᴴ * A⁻¹ * B
  have hfactor : (fromBlocks A B Bᴴ D).det = A.det * S.det := by
    simpa only [invOf_eq_nonsing_inv] using det_fromBlocks₁₁ A B Bᴴ D
  have hS : 0 < S.det :=
    pos_of_mul_pos_right (hfactor ▸ hdet) hA.det_pos.le
  have hdiag : diagonal (fun _ : l ↦ S.det) = S := by
    ext i j
    have : Unique l := uniqueOfSubsingleton i
    rw [Subsingleton.elim j i, diagonal_apply_eq, det_unique, Subsingleton.elim (default : l) i]
  have hSsemidef : S.PosSemidef := hdiag ▸ posSemidef_diagonal_iff.mpr (fun _ ↦ hS.le)
  have hblock : (fromBlocks A B Bᴴ D).PosSemidef := (fromBlocks₁₁ B D hA).mpr hSsemidef
  exact hblock.posDef_iff_det_ne_zero.mpr hdet.ne'

/-- Sylvester’s criterion: a Hermitian matrix over a star-ordered field (for example `ℝ` or
`ℂ` with its standard star order) is positive definite exactly when every leading principal
minor is positive, including the empty minor. For the real symmetric case, see Jun Lu,
Theorem 3.17, in the module references. -/
theorem posDef_iff_forall_det_leadingMinor_pos {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) :
    M.PosDef ↔ ∀ (k : ℕ) (hk : k ≤ n), 0 < (M.leadingBlock k hk).det := by
  refine ⟨fun h k hk ↦ ?_, ?_⟩
  · have := StarOrderedRing.posMulReflectLT 𝕜
    rw [leadingBlock_eq_submatrix]
    exact (h.submatrix (Fin.castLE_injective hk)).det_pos
  induction n with
  | zero => exact fun _ ↦ PosDef.of_isEmpty M
  | succ n ih =>
    intro h
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let T := M.submatrix e e
    have hcast (i : Fin n) : e (Sum.inl i) = Fin.castLE (Nat.le_succ n) i := by
      apply Fin.ext
      simp only [e, finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_castLE]
    have hblock : T.toBlocks₁₁ = M.leadingBlock n (Nat.le_succ n) := by
      ext i j
      simp only [T, toBlocks₁₁, of_apply, submatrix_apply, leadingBlock_apply, hcast]
    have hHerm : (M.leadingBlock n (Nat.le_succ n)).IsHermitian := by
      rw [leadingBlock_eq_submatrix]
      exact hM.submatrix _
    have hlead : T.toBlocks₁₁.PosDef := by
      rw [hblock]
      exact ih hHerm (fun k hk ↦ by
        simpa only [leadingBlock_leadingBlock] using h k (hk.trans (Nat.le_succ n)))
    have hTdet : 0 < T.det := by
      simpa only [T, det_submatrix_equiv_self, leadingBlock_self] using h (n + 1) le_rfl
    have hTpos : T.PosDef := (hlead.posDef_iff_det_pos_of_toBlocks₁₁ (hM.submatrix e)).mpr hTdet
    simpa only [T, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using
      hTpos.submatrix e.symm.injective

/-- The pivots of elimination without pivoting on a positive-definite matrix are positive. -/
theorem PosDef.gaussPivot_pos {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (k : Fin n) :
    0 < gaussPivot A k := by
  have := StarOrderedRing.posMulReflectLT 𝕜
  have hm := (posDef_iff_forall_det_leadingMinor_pos hA.isHermitian).mp hA
  have hp := gaussPivot_ne_zero_of_det_leadingBlock_ne_zero A (m := n)
    fun j hj _ ↦ (hm j hj).ne'
  have h := hm (k + 1) k.isLt
  rw [det_leadingBlock_succ_eq_mul_gaussPivot A k (fun i _ ↦ hp i i.isLt)] at h
  exact pos_of_mul_pos_right h (hm k k.isLt.le).le

/-- A Hermitian matrix over a star-ordered field is positive definite if and only if all pivots
of elimination without pivoting are positive. -/
theorem posDef_iff_forall_gaussPivot_pos {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) :
    M.PosDef ↔ ∀ k, 0 < gaussPivot M k := by
  refine ⟨PosDef.gaussPivot_pos, fun h ↦ (posDef_iff_forall_det_leadingMinor_pos hM).2
    fun k hk ↦ ?_⟩
  rw [det_leadingBlock_eq_prod_gaussPivot M k hk fun i _ ↦ (h i).ne']
  exact (Finset.prod_nonneg fun i _ ↦ (h _).le).lt_of_ne
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ (h _).ne').symm

/-- Over a star-ordered field, a Hermitian matrix is positive definite if and only if its
principal minor on every finite set of indices is positive. -/
theorem posDef_iff_forall_principalMinor_pos {𝕜 ι : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) : A.PosDef ↔ ∀ s : Finset ι, 0 < A.principalMinor s := by
  have := StarOrderedRing.posMulReflectLT 𝕜
  refine ⟨fun h s ↦ ?_, fun h ↦ posDef_iff_submatrix_finset.mpr fun s ↦ ?_⟩
  · rw [principalMinor_def]
    exact (h.submatrix Subtype.val_injective).det_pos
  let g : s ↪ ι := Function.Embedding.subtype (· ∈ s)
  let e := (Fintype.equivFin s).symm
  -- Sylvester's criterion for the restriction of `A` to `s`, reindexed by `Fin #s`.
  have hB : ((A.submatrix g g).submatrix e e).PosDef := by
    refine (posDef_iff_forall_det_leadingMinor_pos ((hA.submatrix g).submatrix e)).mpr
      fun k hk ↦ ?_
    let f : Fin k ↪ s := (Fin.castLEEmb hk).trans e.toEmbedding
    have hf : ⇑f = e ∘ Fin.castLE hk := by
      ext i
      simp [f]
    rw [leadingBlock_eq_submatrix, submatrix_submatrix, ← hf, ← principalMinor_univ,
      principalMinor_submatrix, principalMinor_submatrix]
    exact h _
  -- Reindexing back along `e.symm` gives the restriction of `A` to `s`.
  have hBA : ((A.submatrix g g).submatrix e e).submatrix e.symm e.symm =
      A.submatrix Subtype.val Subtype.val := by
    ext i j
    simp [g]
  rw [← hBA]
  exact hB.submatrix e.symm.injective

end Matrix
