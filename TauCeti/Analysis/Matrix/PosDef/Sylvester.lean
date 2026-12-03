/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Order.Star.Basic

/-!
# Sylvester’s criterion

`Matrix.PosDef.iff_forall_det_leadingMinor_pos` characterizes positive definiteness by the
leading principal minors. Its converse applies `Matrix.PosDef.iff_det_pos_of_toBlocks₁₁_posDef`
one row and column at a time. The block criterion uses `Matrix.det_fromBlocks₁₁` and
`Matrix.PosDef.fromBlocks₁₁` for the Schur complement.
-/

public section

namespace Matrix.PosDef

/-- A Hermitian matrix `T` obtained by bordering a positive definite leading block by
at most one row and column is positive definite exactly when its determinant is positive. -/
theorem iff_det_pos_of_toBlocks₁₁_posDef {𝕜 m l : Type*} [Field 𝕜] [PartialOrder 𝕜]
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
  have := StarOrderedRing.isStrictOrderedRing_of_isDomain 𝕜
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
minor is positive, including the empty minor. See Lu, Theorem 3.17, p. 77, for the real
symmetric case. -/
theorem iff_forall_det_leadingMinor_pos {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) :
    M.PosDef ↔ ∀ (k : ℕ) (hk : k ≤ n), 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  have := StarOrderedRing.isStrictOrderedRing_of_isDomain 𝕜
  have := StarOrderedRing.posMulReflectLT 𝕜
  refine ⟨fun h k hk ↦ (h.submatrix (Fin.castLE_injective hk)).det_pos, ?_⟩
  induction n with
  | zero => exact fun _ ↦
    posDef_iff_dotProduct_mulVec.mpr ⟨hM, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  | succ n ih =>
    intro h
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let T := M.submatrix e e
    have hlead : T.toBlocks₁₁.PosDef := by
      convert ih (hM.submatrix (Fin.castLE (Nat.le_succ n))) (fun k hk ↦ by
        simpa only [submatrix_submatrix, Fin.castLE_comp_castLE] using
          h k (hk.trans (Nat.le_succ n))) using 1
      ext i j
      simp only [T, toBlocks₁₁, of_apply, submatrix_apply, e,
        finSumFinEquiv_apply_left, Fin.castAdd]
    have he : (Fin.castLE le_rfl : Fin (n + 1) → Fin (n + 1)) = id :=
      funext (Fin.castLE_refl le_rfl)
    have hTdet : 0 < T.det := by
      simpa only [T, det_submatrix_equiv_self, he, submatrix_id_id] using h (n + 1) le_rfl
    have hTpos : T.PosDef := (hlead.iff_det_pos_of_toBlocks₁₁_posDef (hM.submatrix e)).mpr hTdet
    simpa only [T, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using
      hTpos.submatrix e.symm.injective

end Matrix.PosDef
