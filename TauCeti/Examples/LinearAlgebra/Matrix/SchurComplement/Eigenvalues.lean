/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.ScalarSquare
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# The rank shift in Schur complement interlacing

Let `M = [[A, B], [Bᴴ, D]]` be positive semidefinite with nonempty trailing block, and let
`A G A = A`. The largest eigenvalue of `S = D - Bᴴ G B` lies between `λ_{rank A}(M)` and
`λ₀(M)` by `Matrix.PosSemidef.eigenvalues₀_le_eigenvalues₀_schur` and
`Matrix.PosSemidef.eigenvalues₀_schur_le`. The examples compute the spectra independently:

* A singular two-by-two pivot and a nonsymmetric generalized inverse give strict inequalities
  `2 - √2 < 1 < 2 + √2`. The rank shift skips just one eigenvalue, not two.
* With four identity blocks, `S = 0` and every eigenvalue skipped by the rank shift is `2`.
  Thus no smaller shift works uniformly, even for invertible pivots.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.SchurComplementExamples

/-- The sorted spectrum of the matrix with all entries `1` except the last diagonal entry `2`.
The first two coordinates form the singular pivot. -/
private theorem eigenvalues₀_singularPivot
    (hM : (fromBlocks (of fun _ _ : Fin 2 ↦ (1 : ℝ))
      (of fun (_ : Fin 2) (_ : Fin 1) ↦ 1) (of fun (_ : Fin 2) (_ : Fin 1) ↦ 1)ᴴ
      !![2]).IsHermitian) :
    hM.eigenvalues₀ = ![2 + √2, 2 - √2, 0] := by
  have h : 0 ≤ 2 - √2 := by linarith [Real.sqrt_two_lt_three_halves]
  refine hM.eigenvalues₀_eq_of_charpoly_eq
    ((antitone_vecEmpty.vecCons h).vecCons (by simp; linarith [Real.one_lt_sqrt_two])) ?_
  rw [← charpoly_reindex finSumFinEquiv, charpoly, det_fin_three]
  -- Expose the three factors indexed by the cardinality of `Fin 2 ⊕ Fin 1`.
  change _ = ∏ k : Fin 3, _
  have h₀ : finSumFinEquiv.symm (0 : Fin 3) = (.inl 0 : Fin 2 ⊕ Fin 1) := by decide
  have h₁ : finSumFinEquiv.symm (1 : Fin 3) = (.inl 1 : Fin 2 ⊕ Fin 1) := by decide
  have h₂ : finSumFinEquiv.symm (2 : Fin 3) = (.inr 0 : Fin 2 ⊕ Fin 1) := by decide
  norm_num [charmatrix_apply, diagonal_apply, reindex_apply, h₀, h₁, h₂,
    Fin.prod_univ_three, map_ofNat]
  have hs : Polynomial.C (√2 : ℝ) ^ 2 = 2 := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  linear_combination Polynomial.X * hs

/-- A rank-one pivot with a nonsymmetric generalized inverse. The unique eigenvalue of the
complement is strictly between the two nonzero eigenvalues of the full matrix. -/
theorem strict_interlacing_singularPivot :
    let A := of fun _ _ : Fin 2 ↦ (1 : ℝ)
    let B := of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)
    let G := !![(0 : ℝ), 1; 0, 0]
    let D := !![(2 : ℝ)]
    let M := fromBlocks A B Bᴴ D
    let S := D - Bᴴ * G * B
    A.rank = 1 ∧ A * G * A = A ∧ S = 1 ∧
      ∃ (hM : M.PosSemidef) (hS : S.PosSemidef),
        hM.isHermitian.eigenvalues₀ = ![2 + √2, 2 - √2, 0] ∧
        hS.isHermitian.eigenvalues₀ 0 = 1 ∧
        hM.isHermitian.eigenvalues₀ 1 < hS.isHermitian.eigenvalues₀ 0 ∧
        hS.isHermitian.eigenvalues₀ 0 < hM.isHermitian.eigenvalues₀ 0 := by
  intro A B G D M S
  have hG : A * G * A = A := by ext; simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hGB : A * G * B = B := by ext; simp [A, G, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : S = 1 := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [S, D, B, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hSp : S.PosSemidef := hS.symm ▸ PosSemidef.one
  have hM : M.PosSemidef := (posSemidef_fromBlocks_iff hG).2 ⟨posSemidef_const_one, hGB, hSp⟩
  have hr : A.rank = 1 := by
    have he : A = vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by ext; simp [A, vecMulVec_apply]
    rw [he]
    exact rank_vecMulVec_eq_one_of_isUnit (i := 0) (j := 0) (by simp [vecMulVec_apply])
  have hspec := eigenvalues₀_singularPivot hM.isHermitian
  have hval : hSp.isHermitian.eigenvalues₀ 0 = 1 := by
    calc
      _ = ∑ k, hSp.isHermitian.eigenvalues₀ k := (Fin.sum_univ_one _).symm
      _ = 1 := by rw [hSp.isHermitian.sum_eigenvalues₀_eq_re_trace, hS]; simp
  refine ⟨hr, hG, hS, hM, hSp, hspec, hval, ?_⟩
  rw [hspec, hval]
  constructor <;> norm_num <;> linarith [Real.one_lt_sqrt_two]

/-- For four identity blocks the Schur complement vanishes. The sorted eigenvalues of the full
matrix are `2` at indices below the rank of the pivot, then `0`. With scalar blocks the
unshifted lower bound would say `2 ≤ 0`. -/
theorem eigenvalues₀_identityBlocks (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    let I := (1 : Matrix n n 𝕜)
    let M := fromBlocks I I Iᴴ I
    let S := I - Iᴴ * I * I
    S = 0 ∧ ∃ (hM : M.PosSemidef) (hS : S.PosSemidef),
      (∀ j, hM.isHermitian.eigenvalues₀ j = if j.val < I.rank then 2 else 0) ∧
      ∀ i j, hM.isHermitian.eigenvalues₀ j ≤ hS.isHermitian.eigenvalues₀ i ↔ I.rank ≤ j.val := by
  intro I M S
  have hS : S = 0 := by simp [S, I]
  have hSp : S.PosSemidef := hS.symm ▸ PosSemidef.zero
  have hM : M.PosSemidef := (posSemidef_fromBlocks_iff (G := I) (by simp [I])).2
    ⟨PosSemidef.one, by simp [I], hSp⟩
  have hr : M.rank = I.rank := by
    unfold M
    rw [rank_fromBlocks_eq_add_rank_sub I (G := I) (by simp [I]) (by simp [I])]
    simp [I]
  -- Subtracting the identity gives the involution interchanging the two summands.
  have hT := hM.isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all (-1 : ℝ)))
  have hsq : (M + (-1 : ℝ) • 1) * (M + (-1 : ℝ) • 1) = (1 : ℝ) • 1 := by
    simp [M, I, ← fromBlocks_one, fromBlocks_neg, fromBlocks_add, fromBlocks_multiply]
  refine ⟨hS, hM, hSp, ?_, ?_⟩
  · intro j
    split
    · have hp := (hM.eigenvalues₀_pos_iff j).2 (by rwa [hr])
      have he := hT.eigenvalues₀_sq_eq_of_mul_self_eq_smul_one hsq j
      rw [hM.isHermitian.eigenvalues₀_add_smul_one _ hT, Pi.add_apply] at he
      nlinarith
    · exact (hM.eigenvalues₀_eq_zero_iff j).2 (by rw [hr]; omega)
  · intro i j
    rw [hSp.isHermitian.eigenvalues₀_eq_zero_iff.mpr hS, Pi.zero_apply,
      ← not_lt, hM.eigenvalues₀_pos_iff, hr, not_lt]

end TauCeti.SchurComplementExamples
