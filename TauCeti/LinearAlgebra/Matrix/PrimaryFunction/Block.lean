/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block.Polynomial

/-!
# The primary matrix function of block matrices and the Jordan-form definition

The primary function `TauCeti.primaryFunction` is computed block by block. Of a block upper
triangular matrix it is block upper triangular, with the primary functions of the diagonal blocks
on its diagonal, and of a block diagonal matrix it is block diagonal. At a Jordan block `J_k(μ)`
it is the upper triangular Toeplitz matrix `TauCeti.jetToeplitz k (jet μ)` of the jet at `μ`.
Together with similarity and reindexing, this gives the second classical definition of `f(A)`:
for every Jordan form `A = Z J Z⁻¹`, the primary function is `Z f(J) Z⁻¹`, where `f` acts on each
Jordan block of `J` through the Toeplitz matrix of the jet
(`TauCeti.primaryFunction_eq_conj_blockDiagonal`).

The block identities hold because a Hermite interpolant on the spectrum of the whole matrix is one
on the spectrum of each diagonal block: the minimal polynomial of a diagonal block divides that of
the whole matrix, so the block has smaller indices and fewer eigenvalues.

## Main results

* `TauCeti.primaryFunction_fromBlocks_zero₂₁`: block upper triangular matrices.
* `TauCeti.primaryFunction_fromBlocks_zero₁₂_zero₂₁`, `TauCeti.primaryFunction_blockDiagonal'`:
  block diagonal matrices.
* `TauCeti.primaryFunction_jordanBlock`: `f(J_k(μ))` is the Toeplitz matrix of the jet at `μ`.
* `TauCeti.primaryFunction_eq_conj_blockDiagonal`: the Jordan-form definition.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.2, p. 3;
  Thm. 1.12, p. 8; Thm. 1.13 (f), (g), p. 11.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **Block upper triangular matrices.** The primary function of a block upper triangular matrix
is block upper triangular, with the primary functions of the diagonal blocks on its diagonal. -/
theorem primaryFunction_fromBlocks_zero₂₁ {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] (A₁₁ : Matrix p p K) (A₁₂ : Matrix p q K) (A₂₂ : Matrix q q K)
    (jet : K → ℕ → K) :
    ∃ Y, primaryFunction (fromBlocks A₁₁ A₁₂ 0 A₂₂) jet =
      fromBlocks (primaryFunction A₁₁ jet) Y 0 (primaryFunction A₂₂ jet) := by
  set A := fromBlocks A₁₁ A₁₂ 0 A₂₂
  obtain ⟨Y₀, hY₀⟩ := exists_aeval_fromBlocks_zero₂₁ A₁₁ A₁₂ A₂₂ (minpoly K A)
  rw [minpoly.aeval, ← fromBlocks_zero, fromBlocks_inj] at hY₀
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A jet
  obtain ⟨Y, hY⟩ := exists_aeval_fromBlocks_zero₂₁ (R := K) A₁₁ A₁₂ A₂₂ r
  refine ⟨Y, ?_⟩
  rw [primaryFunction_eq_aeval hr, hY,
    primaryFunction_eq_aeval (hr.of_minpoly_dvd (minpoly.dvd K _ hY₀.1.symm)),
    primaryFunction_eq_aeval (hr.of_minpoly_dvd (minpoly.dvd K _ hY₀.2.2.2.symm))]

/-- **Block diagonal matrices.** `f(diag(A₁₁, A₂₂)) = diag(f(A₁₁), f(A₂₂))`. -/
theorem primaryFunction_fromBlocks_zero₁₂_zero₂₁ {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (A₁₁ : Matrix p p K) (A₂₂ : Matrix q q K) (jet : K → ℕ → K) :
    primaryFunction (fromBlocks A₁₁ 0 0 A₂₂) jet =
      fromBlocks (primaryFunction A₁₁ jet) 0 0 (primaryFunction A₂₂ jet) := by
  obtain ⟨Y, hY⟩ := primaryFunction_fromBlocks_zero₂₁ A₁₁ 0 A₂₂ jet
  obtain ⟨Y', hY'⟩ := primaryFunction_fromBlocks_zero₂₁ A₁₁ᵀ 0 A₂₂ᵀ jet
  have h := primaryFunction_transpose (fromBlocks A₁₁ 0 0 A₂₂) jet
  simp only [fromBlocks_transpose, transpose_zero] at h
  rw [hY', hY, fromBlocks_transpose, ← primaryFunction_transpose, ← primaryFunction_transpose,
    fromBlocks_inj] at h
  rw [hY, ← transpose_eq_zero.1 h.2.2.1.symm]

/-- **Block diagonal matrices.** The primary function of a block diagonal matrix with any number
of blocks is the block diagonal matrix of the primary functions of the blocks. -/
theorem primaryFunction_blockDiagonal' {o : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (M : ∀ i, Matrix (m i) (m i) K)
    (jet : K → ℕ → K) :
    primaryFunction (blockDiagonal' M) jet = blockDiagonal' fun i ↦ primaryFunction (M i) jet := by
  have hdvd (i : o) : minpoly K (M i) ∣ minpoly K (blockDiagonal' M) := by
    refine minpoly.dvd K _ ?_
    have h : blockDiagonal' (fun i ↦ aeval (M i) (minpoly K (blockDiagonal' M))) =
        blockDiagonal' 0 := by
      rw [← aeval_pi_apply, ← blockDiagonal'AlgHom_apply (R := K), ← aeval_algHom_apply,
        blockDiagonal'AlgHom_apply, minpoly.aeval, blockDiagonal'_zero]
    exact congrFun (blockDiagonal'_injective h) i
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant (blockDiagonal' M) jet
  rw [primaryFunction_eq_aeval hr, ← blockDiagonal'AlgHom_apply (R := K), aeval_algHom_apply,
    blockDiagonal'AlgHom_apply, aeval_pi_apply]
  exact congrArg blockDiagonal' <| funext fun i ↦
    (primaryFunction_eq_aeval (hr.of_minpoly_dvd (hdvd i))).symm

/-- **The primary function at a Jordan block.** `f(J_k(μ))` is the upper triangular Toeplitz
matrix of the jet at `μ`: its entry `(i, j)` is `jet μ (j - i) / (j - i)!` for `i ≤ j`. -/
theorem primaryFunction_jordanBlock (k : ℕ) (μ : K) (jet : K → ℕ → K) :
    primaryFunction (jordanBlock k μ) jet = jetToeplitz k (jet μ) := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant (jordanBlock k μ) jet
  rw [primaryFunction_eq_aeval hr, aeval_jordanBlock]
  refine jetToeplitz_congr fun j hj ↦ ?_
  obtain ⟨hspec, hindex⟩ := spectrum_jordanBlock (by omega : 0 < k) μ
  exact hr.eval_iterate_derivative (by rw [hspec]; rfl) (by rwa [hindex])

/-- **The Jordan-form definition of the primary function.** For every Jordan form
`A = Z J Z⁻¹`, with `J` block diagonal with Jordan blocks `J_{m k}(μ k)`, the primary function
is `Z f(J) Z⁻¹`, where `f(J)` is block diagonal with the Toeplitz matrices of the jet at the
`μ k`. -/
theorem primaryFunction_eq_conj_blockDiagonal {n ι : Type*} [Fintype n] [DecidableEq n]
    [Finite ι] [DecidableEq ι] (A : Matrix n n K) (jet : K → ℕ → K) (m : ι → ℕ) (μ : ι → K)
    (e : (Σ k, Fin (m k)) ≃ n) {Z : Matrix n n K} (hZ : IsUnit Z)
    (hA : A = Z * reindex e e (blockDiagonal' fun k ↦ jordanBlock (m k) (μ k)) * Z⁻¹) :
    primaryFunction A jet =
      Z * reindex e e (blockDiagonal' fun k ↦ jetToeplitz (m k) (jet (μ k))) * Z⁻¹ := by
  have := Fintype.ofFinite ι
  simp only [hA, primaryFunction_conj _ _ hZ, primaryFunction_reindex,
    primaryFunction_blockDiagonal', primaryFunction_jordanBlock]

end TauCeti
