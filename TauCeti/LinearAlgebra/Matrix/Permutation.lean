/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Permutation matrices: multiplication, basis action, and nonnegative sums

Multiplying a matrix on the left by `Matrix.permMatrixHom σ` permutes its rows by `σ.symm`, and
multiplying on the right permutes its columns by `σ`. In the standard basis
`Finsupp.basisSingleOne`, `Matrix.permMatrixHom σ` is the matrix of the permutation endomorphism
`Finsupp.lmapDomain R R σ`. Over a nontrivial coefficient ring, the permutation matrix determines
the permutation.

Each permutation's weight bounds the entries on its diagonal in a nonnegative weighted
sum of permutation matrices. This lets support arguments recover a whole permutation
diagonal from a positive weight. A positively weighted combination of permutations, each
lying in the support of a matrix `K` and together covering it, has the zero pattern of `K`.

## Main results

* `Equiv.Perm.permMatrix_nonneg`: every entry of a permutation matrix is nonnegative.
* `Equiv.Perm.permMatrix_injective`, `Equiv.Perm.permMatrix_inj`: over a nontrivial coefficient
  ring, a permutation is determined by its permutation matrix.
* `Matrix.permMatrixHom_mul`, `Matrix.permMatrixHom_mul_apply`: multiplying on the left by
  `permMatrixHom σ` permutes rows by `σ.symm`.
* `Matrix.mul_permMatrixHom`, `Matrix.mul_permMatrixHom_apply`: multiplying on the right by
  `permMatrixHom σ` permutes columns by `σ`.
* `Matrix.diagonal_mul_permMatrix`: moving a diagonal matrix past a permutation matrix relabels
  its diagonal entries.
* `LinearMap.toMatrix_basisSingleOne_lmapDomain`: in `Finsupp.basisSingleOne`, the matrix of
  `Finsupp.lmapDomain R R σ` is `Matrix.permMatrixHom σ`.
* `Matrix.weight_le_sum_permMatrix`: a nonnegative weighted sum of permutation matrices has entries
  on each included diagonal at least as large as that permutation's weight.
* `Matrix.sum_smul_permMatrix_apply_eq_zero_iff`: a positively weighted sum of permutations
  covering the support of `K` has the zero pattern of `K`.
-/

public section

namespace Equiv.Perm

/-- The `(i, j)` entry of the permutation matrix of `σ` is `1` if `j = σ i` and `0` otherwise. -/
theorem permMatrix_apply {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix R i j = if j = σ i then 1 else 0 := by
  rw [permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]

/-- Every entry of a permutation matrix is nonnegative. -/
theorem permMatrix_nonneg {n R : Type*} [DecidableEq n]
    [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (σ : Equiv.Perm n) (i j : n) :
    0 ≤ σ.permMatrix R i j := by
  simp only [PEquiv.toMatrix_toPEquiv_apply]
  exact (Pi.single_nonneg (α := fun _ : n ↦ R)).2 zero_le_one _

/-- Over a nontrivial coefficient ring, a permutation is determined by its permutation
matrix. -/
theorem permMatrix_injective {n R : Type*} [DecidableEq n] [MulZeroOneClass R] [Nontrivial R] :
    Function.Injective fun σ : Equiv.Perm n ↦ σ.permMatrix R := fun σ τ h ↦
  Equiv.ext fun x ↦ Option.some_injective _ <| by
    simpa only [Equiv.toPEquiv_apply] using PEquiv.ext_iff.mp (PEquiv.toMatrix_injective h) x

/-- Over a nontrivial coefficient ring, two permutations have the same permutation matrix
exactly when they are equal. -/
@[simp]
theorem permMatrix_inj {n R : Type*} [DecidableEq n] [MulZeroOneClass R] [Nontrivial R]
    {σ τ : Equiv.Perm n} : σ.permMatrix R = τ.permMatrix R ↔ σ = τ :=
  permMatrix_injective.eq_iff

end Equiv.Perm

namespace Matrix

/-- Multiplying a matrix on the left by `permMatrixHom σ` permutes its rows by `σ.symm`. -/
theorem permMatrixHom_mul {m k R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (M : Matrix m k R) :
    permMatrixHom (R := R) σ * M = M.submatrix σ.symm id := by
  rw [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.inv_def]

/-- Entrywise form of `Matrix.permMatrixHom_mul`:
`(permMatrixHom σ * M) i j = M (σ.symm i) j`. -/
theorem permMatrixHom_mul_apply {m k R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (M : Matrix m k R) (i : m) (j : k) :
    (permMatrixHom (R := R) σ * M) i j = M (σ.symm i) j := by
  rw [permMatrixHom_mul, submatrix_apply, id]

/-- Multiplying a matrix on the right by `permMatrixHom σ` permutes its columns by `σ`. -/
theorem mul_permMatrixHom {l m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix l m R) (σ : Equiv.Perm m) :
    M * permMatrixHom (R := R) σ = M.submatrix id σ := by
  rw [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Equiv.Perm.inv_def,
    Equiv.symm_symm]

/-- Entrywise form of `Matrix.mul_permMatrixHom`: `(M * permMatrixHom σ) i j = M i (σ j)`. -/
theorem mul_permMatrixHom_apply {l m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix l m R) (σ : Equiv.Perm m) (i : l) (j : m) :
    (M * permMatrixHom (R := R) σ) i j = M i (σ j) := by
  rw [mul_permMatrixHom, submatrix_apply, id]

/-- Moving a diagonal matrix past the permutation matrix of `σ` relabels its diagonal entries by
`σ.symm`. -/
theorem diagonal_mul_permMatrix {m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (x : m → R) :
    diagonal x * σ.permMatrix R = σ.permMatrix R * diagonal (x ∘ σ.symm) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Function.comp_apply]
  split_ifs with h
  · subst h
    simp
  · simp

end Matrix

namespace LinearMap

/-- In the standard basis `Finsupp.basisSingleOne`, the matrix of the permutation endomorphism
`Finsupp.lmapDomain R R σ` is `Matrix.permMatrixHom σ`. -/
theorem toMatrix_basisSingleOne_lmapDomain {n R : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] (σ : Equiv.Perm n) :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (Finsupp.lmapDomain R R σ) = Matrix.permMatrixHom (R := R) σ := by
  ext p q
  simp [LinearMap.toMatrix_apply, Finsupp.single_apply, Matrix.permMatrixHom_apply,
    PEquiv.toMatrix_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]

end LinearMap

namespace Matrix

variable {n R : Type*} [DecidableEq n]
  [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- A nonnegative weighted sum of permutation matrices has entries on each included
permutation diagonal at least as large as that permutation's weight. -/
theorem weight_le_sum_permMatrix (s : Finset (Equiv.Perm n)) (w : Equiv.Perm n → R)
    (hw : ∀ τ ∈ s, 0 ≤ w τ) {σ : Equiv.Perm n} (hσ : σ ∈ s) (k : n) :
    w σ ≤ (∑ τ ∈ s, w τ • τ.permMatrix R) k (σ k) := by
  simpa [Matrix.sum_apply, smul_apply, smul_eq_mul, PEquiv.toMatrix_toPEquiv_apply] using
    (Finset.single_le_sum (f := fun τ ↦ w τ * τ.permMatrix R k (σ k))
      (fun τ hτ ↦ mul_nonneg (hw τ hτ) (τ.permMatrix_nonneg k (σ k))) hσ)

end Matrix

namespace Matrix

/-- A combination of permutation matrices over a set `s` of permutations with positive weights
`w`, each of which stays inside the support of `K` and which together cover the support, has the
zero pattern of `K`. -/
theorem sum_smul_permMatrix_apply_eq_zero_iff {n α R : Type*} [DecidableEq n] [Zero α]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {K : Matrix n n α}
    {s : Finset (Equiv.Perm n)} {w : Equiv.Perm n → R} (hw : ∀ σ ∈ s, 0 < w σ)
    (hsub : ∀ σ ∈ s, ∀ k, K k (σ k) ≠ 0) (hcover : ∀ i j, K i j ≠ 0 → ∃ σ ∈ s, σ i = j)
    (i j : n) :
    (∑ σ ∈ s, w σ • σ.permMatrix R) i j = 0 ↔ K i j = 0 := by
  constructor
  · intro hzero
    by_contra hij
    obtain ⟨σ, hσmem, hσij⟩ := hcover i j hij
    have hle : w σ ≤ (∑ σ ∈ s, w σ • σ.permMatrix R) i j := by
      simpa only [hσij] using
        weight_le_sum_permMatrix s w (fun τ hτ ↦ (hw τ hτ).le) hσmem i
    exact ((hw σ hσmem).trans_le hle).ne' hzero
  · intro hij
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro σ hσ
    have hσij : σ i ≠ j := by
      intro heq
      exact hsub σ hσ i (heq ▸ hij)
    simp only [PEquiv.toMatrix_toPEquiv_apply]
    simp [hσij]

end Matrix
