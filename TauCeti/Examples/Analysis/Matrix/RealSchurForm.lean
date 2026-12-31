/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Real

/-!
# Reordering the blocks of a real Schur form

The matrix `[[0, -1], [1, 0]] ⊕ [3]` is in real Schur form with the blocks in the order
`{I, -I}`, `{3}`. A permutation matrix brings it to the real Schur form `[3] ⊕ [[0, -1], [1, 0]]`,
with the blocks in the other order. The blocks cannot be made smaller: no real matrix has a real
Schur form with the spectra `{I}` and `{-I}`, although these add up to the spectrum of the rotation
`[[0, -1], [1, 0]]`. This is why `Matrix.exists_orthogonal_isRealSchurForm_aroots_iff` asks for
pairs of conjugate nonreal eigenvalues.
-/

public section

open Matrix Polynomial

namespace TauCeti.Examples.RealSchurForm

/-- The rotation by a quarter turn, followed by the block `[3]`. -/
def rotationThree : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 3]

/-- The block `[3]`, followed by the rotation by a quarter turn. -/
def threeRotation : Matrix (Fin 3) (Fin 3) ℝ := !![3, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The permutation matrix that moves the last basis vector to the front. -/
def cyclicPerm : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

private theorem transpose_cyclicPerm : cyclicPermᵀ = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicPerm, transpose_apply]

theorem cyclicPerm_mem_orthogonalGroup : cyclicPerm ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_cyclicPerm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicPerm]

/-- The permutation similarity exchanges the two blocks. -/
theorem transpose_cyclicPerm_mul_mul :
    cyclicPermᵀ * rotationThree * cyclicPerm = threeRotation := by
  rw [transpose_cyclicPerm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicPerm, rotationThree, threeRotation]

/-- After the exchange, the matrix is in real Schur form with a block of order one followed by a
block of order two. -/
theorem isRealSchurForm_threeRotation :
    IsRealSchurForm threeRotation (![0, 1, 1] : Fin 3 → Fin 2) where
  monotone := by decide
  blockTriangular i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [threeRotation]
  card_eq_one_or := by
    refine Fin.forall_fin_two.2 ⟨.inl (by decide), .inr ⟨by decide, fun x ↦ ?_⟩⟩
    -- the block is the rotation, whose characteristic polynomial is `X ^ 2 + 1`
    let e : Fin 2 ≃ {i : Fin 3 // (![0, 1, 1] : Fin 3 → Fin 2) i = 1} :=
      (finSuccAboveEquiv 0).trans (Equiv.subtypeEquivRight (by decide))
    have he : threeRotation.toSquareBlock (![0, 1, 1] : Fin 3 → Fin 2) 1 =
        reindex e e !![0, -1; 1, 0] := by
      ext i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
      fin_cases i <;> fin_cases j <;> simp [e, threeRotation, finSuccAboveEquiv_apply]
    rw [he, charpoly_reindex, charpoly_fin_two]
    simpa using (by positivity : x ^ 2 + 1 ≠ 0)

/-- The spectra `{I}` and `{-I}` are not those of the diagonal blocks of a real Schur form. -/
theorem not_exists_isRealSchurForm_aroots_I_neg_I {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ¬ ∃ Q ∈ orthogonalGroup (Fin n) ℝ, ∃ b : Fin n → Fin 2, IsRealSchurForm (Qᵀ * A * Q) b ∧
      ∀ a, ((Qᵀ * A * Q).toSquareBlock b a).charpoly.aroots ℂ =
        ![{Complex.I}, {-Complex.I}] a := by
  rw [exists_orthogonal_isRealSchurForm_aroots_iff]
  rintro ⟨h, -⟩
  obtain ⟨r, hr⟩ | ⟨z, -, hz⟩ := h 0
  · simpa using congrArg Complex.im (Multiset.singleton_inj.1 hr)
  · simpa using congrArg Multiset.card hz

end TauCeti.Examples.RealSchurForm
