/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol

import TauCeti.LinearAlgebra.Reflection
import Mathlib.Tactic.LinearCombination

/-!
# Signed factorization of matrix mutation

An extended matrix with `B (row k) k = 0` admits the factorization
`μₖ(B) = Eε * B * Fε` for either sign `ε = ±1`. Both factors are involutions for every
integer parameter. The left factor also acts on the lattice of Laurent exponents.

Each matrix product requires only its contracted index to be finite. Even with infinitely
many rows or columns, mutation preserves cardinal rank and column independence after
scalar change to any ring. The corresponding factorization acts on finitely supported
coefficients and arbitrary column vectors.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics 195
  (2005), §3, equations (3.2)–(3.4).
* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §1.
-/

public section

namespace TauCeti

open Matrix

variable {I K I' K' : Type*} (row : K ↪ I) (B : Matrix I K ℤ) (k : K) (ε : ℤ)

section Left

variable [DecidableEq I]

/-- The left mutation factor `Eε`: the identity with column `row k` replaced by
`-1` on its diagonal and `[-ε * B i k]₊` elsewhere. -/
def matrixMutationLeft : Matrix I I ℤ :=
  (1 : Matrix I I ℤ).updateCol (row k) fun i ↦
    if i = row k then -1 else (-ε * B i k)⁺

/-- The entries of the left mutation factor. -/
theorem matrixMutationLeft_apply (i j : I) :
    matrixMutationLeft row B k ε i j =
      if j = row k then (if i = row k then -1 else (-ε * B i k)⁺) else (1 : Matrix I I ℤ) i j := by
  simp [matrixMutationLeft, updateCol_apply]

@[simp]
theorem matrixMutationLeft_apply_col (i : I) :
    matrixMutationLeft row B k ε i (row k) = if i = row k then -1 else (-ε * B i k)⁺ := by
  simp [matrixMutationLeft_apply]

@[simp]
theorem matrixMutationLeft_apply_of_ne (i : I) {j : I} (hj : j ≠ row k) :
    matrixMutationLeft row B k ε i j = (1 : Matrix I I ℤ) i j := by
  simp [matrixMutationLeft_apply, hj]

/-- The left factor commutes with injective row restriction when the selected row agrees. -/
theorem matrixMutationLeft_submatrix [DecidableEq I'] {row' : K' ↪ I'} {f : I' → I}
    {g : K' → K} (hf : Function.Injective f) (k : K') (h : f (row' k) = row (g k)) :
    matrixMutationLeft row' (B.submatrix f g) k ε =
      (matrixMutationLeft row B (g k) ε).submatrix f f := by
  ext i j
  have hrow (a : I') : f a = row (g k) ↔ a = row' k := by rw [← h, hf.eq_iff]
  simp only [matrixMutationLeft_apply, submatrix_apply, Matrix.one_apply, hrow, hf.eq_iff]

/-- Negating the matrix exchanges the sign of its left mutation factor. -/
@[simp]
theorem matrixMutationLeft_neg :
    matrixMutationLeft row (-B) k ε = matrixMutationLeft row B k (-ε) := by
  ext i j
  simp [matrixMutationLeft_apply]

variable [Fintype I]

/-- Left multiplication by `Eε` negates the selected row and adds a multiple of that row
to every other row. -/
theorem matrixMutationLeft_mul_apply {J : Type*} (A : Matrix I J ℤ) (i : I) (j : J) :
    (matrixMutationLeft row B k ε * A) i j =
      if i = row k then -A i j else A i j + (-ε * B i k)⁺ * A (row k) j := by
  by_cases hi : i = row k
  · subst i
    simp +contextual [Matrix.mul_apply, matrixMutationLeft_apply, ite_mul, eq_comm]
  · have hrow (l : I) : matrixMutationLeft row B k ε i l =
        (1 : Matrix I I ℤ) i l + if l = row k then (-ε * B i k)⁺ else 0 := by
      by_cases hl : l = row k <;> simp [matrixMutationLeft_apply, hl, hi, Matrix.one_apply]
    simp [Matrix.mul_apply, hrow, add_mul, Finset.sum_add_distrib, ite_mul, hi, Matrix.one_apply]

/-- The left mutation factor negates the selected vector entry and adds a multiple
of that entry to every other entry. -/
theorem matrixMutationLeft_mulVec_apply (v : I → ℤ) (i : I) :
    (matrixMutationLeft row B k ε *ᵥ v) i =
      if i = row k then -v i else v i + (-ε * B i k)⁺ * v (row k) := by
  rw [← Matrix.replicateCol_apply (ι := Unit) (matrixMutationLeft row B k ε *ᵥ v) i (),
    Matrix.replicateCol_mulVec, matrixMutationLeft_mul_apply]
  simp only [Matrix.replicateCol_apply]

/-- The left mutation factor fixes vectors whose selected entry is zero. -/
theorem matrixMutationLeft_mulVec_of_zero {v : I → ℤ} (hv : v (row k) = 0) :
    matrixMutationLeft row B k ε *ᵥ v = v := by
  funext i
  by_cases hi : i = row k <;> simp [matrixMutationLeft_mulVec_apply, hi, hv]

/-- The left mutation factor is its own inverse, for every integer parameter. -/
@[simp]
theorem matrixMutationLeft_mul_self :
    matrixMutationLeft row B k ε * matrixMutationLeft row B k ε = 1 := by
  ext i j
  rw [matrixMutationLeft_mul_apply]
  by_cases hi : i = row k <;> by_cases hj : j = row k <;>
    simp [matrixMutationLeft_apply, hi, hj, Matrix.one_apply, eq_comm]

end Left

section Lattice

/-- The signed left mutation factor acting on the lattice of Laurent exponents. -/
noncomputable def latticeMutation [Finite I] : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) :=
  letI := Classical.typeDecidableEq I
  letI := Fintype.ofFinite I
  Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne (matrixMutationLeft row B k ε)

/-- In the standard basis, signed lattice mutation has matrix `matrixMutationLeft`. -/
theorem toMatrix_latticeMutation [Fintype I] [DecidableEq I] :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        (latticeMutation row B k ε) = matrixMutationLeft row B k ε := by
  rw [latticeMutation, Subsingleton.elim (Fintype.ofFinite I) ‹Fintype I›,
    Subsingleton.elim (Classical.typeDecidableEq I) ‹DecidableEq I›, LinearMap.toMatrix_toLin]

variable [Finite I]

/-- Signed lattice mutation negates the selected coordinate and adds a multiple of it to each
other coordinate. -/
theorem latticeMutation_apply (a : I →₀ ℤ) (i : I) [Decidable (i = row k)] :
    latticeMutation row B k ε a i =
      if i = row k then -a (row k) else a i + a (row k) * (-ε * B i k)⁺ := by
  classical
  let := Fintype.ofFinite I
  have h := congrFun (LinearMap.toMatrix_mulVec_repr Finsupp.basisSingleOne
    Finsupp.basisSingleOne (latticeMutation row B k ε) a) i
  by_cases hi : i = row k <;>
    simpa [toMatrix_latticeMutation, matrixMutationLeft_mulVec_apply, hi, mul_comm] using h.symm

/-- Signed lattice mutation negates the selected coordinate. -/
@[simp]
theorem latticeMutation_apply_row (a : I →₀ ℤ) :
    latticeMutation row B k ε a (row k) = -a (row k) := by
  classical
  simp [latticeMutation_apply]

/-- Applying the same signed lattice mutation twice recovers the original exponent. -/
@[simp]
theorem latticeMutation_latticeMutation (a : I →₀ ℤ) :
    latticeMutation row B k ε (latticeMutation row B k ε a) = a := by
  classical
  let := Fintype.ofFinite I
  rw [latticeMutation, ← Matrix.toLin_mul_apply, matrixMutationLeft_mul_self, Matrix.toLin_one,
    LinearMap.id_apply]

/-- The signed lattice map is an involution for every integer parameter. -/
theorem latticeMutation_involutive : Function.Involutive (latticeMutation row B k ε) :=
  latticeMutation_latticeMutation row B k ε

end Lattice

section Right

variable [DecidableEq K]

/-- The right mutation factor `Fε`: the identity with row `k` replaced by `-1` on
its diagonal and `[ε * B (row k) j]₊` elsewhere. -/
def matrixMutationRight : Matrix K K ℤ :=
  (1 : Matrix K K ℤ).updateRow k fun j ↦
    if j = k then -1 else (ε * B (row k) j)⁺

/-- The entries of the right mutation factor. -/
theorem matrixMutationRight_apply (i j : K) :
    matrixMutationRight row B k ε i j =
      if i = k then (if j = k then -1 else (ε * B (row k) j)⁺) else (1 : Matrix K K ℤ) i j := by
  simp [matrixMutationRight, updateRow_apply]

@[simp]
theorem matrixMutationRight_apply_row (j : K) :
    matrixMutationRight row B k ε k j = if j = k then -1 else (ε * B (row k) j)⁺ := by
  simp [matrixMutationRight_apply]

@[simp]
theorem matrixMutationRight_apply_of_ne {i : K} (hi : i ≠ k) (j : K) :
    matrixMutationRight row B k ε i j = (1 : Matrix K K ℤ) i j := by
  simp [matrixMutationRight_apply, hi]

/-- The right factor commutes with injective column restriction when the selected row agrees. -/
theorem matrixMutationRight_submatrix [DecidableEq K'] {row' : K' ↪ I'} {f : I' → I}
    {g : K' → K} (hg : Function.Injective g) (k : K') (h : f (row' k) = row (g k)) :
    matrixMutationRight row' (B.submatrix f g) k ε =
      (matrixMutationRight row B (g k) ε).submatrix g g := by
  ext i j
  simp only [matrixMutationRight_apply, submatrix_apply, Matrix.one_apply, hg.eq_iff, h]

/-- Negating the matrix exchanges the sign of its right mutation factor. -/
@[simp]
theorem matrixMutationRight_neg :
    matrixMutationRight row (-B) k ε = matrixMutationRight row B k (-ε) := by
  ext i j
  simp [matrixMutationRight_apply]

/-- The right factor is the transpose of the left factor for the transposed principal
block with opposite sign. -/
theorem matrixMutationRight_eq_transpose :
    matrixMutationRight row B k ε =
      (matrixMutationLeft (Function.Embedding.refl K) (B.submatrix row id)ᵀ k (-ε))ᵀ := by
  ext i j
  simp [matrixMutationRight_apply, matrixMutationLeft_apply, Matrix.one_apply, eq_comm]

variable [Fintype K]

/-- Right multiplication by `Fε` negates the selected column and adds a multiple of that
column to every other column. -/
theorem mul_matrixMutationRight_apply {J : Type*} (A : Matrix J K ℤ) (i : J) (j : K) :
    (A * matrixMutationRight row B k ε) i j =
      if j = k then -A i j else A i j + A i k * (ε * B (row k) j)⁺ := by
  rw [matrixMutationRight_eq_transpose, ← Matrix.transpose_transpose A, ← Matrix.transpose_mul]
  simp [matrixMutationLeft_mul_apply, mul_comm]

/-- The right mutation factor is its own inverse, for every integer parameter. -/
@[simp]
theorem matrixMutationRight_mul_self :
    matrixMutationRight row B k ε * matrixMutationRight row B k ε = 1 := by
  rw [matrixMutationRight_eq_transpose, ← Matrix.transpose_mul, matrixMutationLeft_mul_self,
    Matrix.transpose_one]

end Right

section Factorization

variable [DecidableEq I] [DecidableEq K]

/-- The left factor after mutation in the same direction uses the opposite sign at the
original matrix. -/
@[simp]
theorem matrixMutationLeft_matrixMutation :
    matrixMutationLeft row (matrixMutation row B k) k ε = matrixMutationLeft row B k (-ε) := by
  ext i j
  simp [matrixMutationLeft_apply, matrixMutation_apply_col]

/-- The right factor after mutation in the same direction uses the opposite sign at the
original matrix. -/
@[simp]
theorem matrixMutationRight_matrixMutation :
    matrixMutationRight row (matrixMutation row B k) k ε = matrixMutationRight row B k (-ε) := by
  ext i j
  simp [matrixMutationRight_apply, matrixMutation_apply_row]

private theorem matrixMutation_apply_signed {i : I} {j : K}
    (hi : i ≠ row k) (hj : j ≠ k) (hε : ε = 1 ∨ ε = -1) :
    matrixMutation row B k i j = B i j + (-ε * B i k)⁺ * B (row k) j +
      B i k * (ε * B (row k) j)⁺ := by
  rw [matrixMutation_apply_of_ne hi hj]
  rcases hε with rfl | rfl
  · simp only [neg_mul, one_mul, posPart_neg]
    linear_combination (B (row k) j)⁺ * (posPart_sub_negPart (B i k)) +
      (B i k)⁻ * (posPart_sub_negPart (B (row k) j))
  · simp only [neg_neg, one_mul, neg_one_mul, posPart_neg]
    linear_combination (B (row k) j)⁻ * (posPart_sub_negPart (B i k)) +
      (B i k)⁺ * (posPart_sub_negPart (B (row k) j))

/-- Signed factorization of extended matrix mutation. Only the selected diagonal entry
must vanish. -/
theorem matrixMutation_eq_mul [Fintype I] [Fintype K] (hkk : B (row k) k = 0)
    (hε : ε = 1 ∨ ε = -1) :
    matrixMutation row B k = matrixMutationLeft row B k ε * B * matrixMutationRight row B k ε := by
  ext i j
  rw [mul_matrixMutationRight_apply, matrixMutationLeft_mul_apply,
    matrixMutationLeft_mul_apply]
  by_cases hi : i = row k
  · subst i
    by_cases hj : j = k <;> simp [hkk, hj]
  by_cases hj : j = k
  · simp [hj, hi, hkk]
  simp [hi, hj, hkk, matrixMutation_apply_signed row B k ε hi hj hε]

end Factorization

section Columns

variable [DecidableEq I] [DecidableEq K] {R : Type*} [Ring R]

-- Realize the positive-sign factors as reflections. The right one acts on finitely
-- supported coefficients, so evaluating its defining linear form needs only a finite sum.
private theorem exists_linearCombination_matrixMutation (hkk : B (row k) k = 0) :
    ∃ (E : (I → R) ≃ₗ[R] (I → R)) (F : (K →₀ R) ≃ₗ[R] (K →₀ R)),
      Finsupp.linearCombination R ((matrixMutation row B k).map (Int.castRingHom R)).col =
        E.toLinearMap ∘ₗ Finsupp.linearCombination R (B.map (Int.castRingHom R)).col ∘ₗ
          F.toLinearMap := by
  let x : I → R := fun i ↦ if i = row k then 2 else -↑(B i k)⁻
  let p : (I → R) →ₗ[R] R := LinearMap.proj (row k)
  let y : K → R := fun j ↦ if j = k then 2 else -↑(B (row k) j)⁺
  let q := Finsupp.linearCombination R y
  have hp : p x = 2 := by simp [p, x]
  have hq : q (Finsupp.single k 1) = 2 := by simp [q, y]
  refine ⟨LinearEquiv.ofInvolutive _ (LinearMap.involutive_id_sub_smulRight hp),
    LinearEquiv.ofInvolutive _ (LinearMap.involutive_id_sub_smulRight hq), ?_⟩
  ext j i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofInvolutive,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, q,
    Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul, map_sub, map_smul,
    p, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
    Matrix.map_apply, Int.coe_castRingHom]
  by_cases hi : i = row k
  · subst i
    simp [hkk, x, mul_two]
  by_cases hj : j = k
  · subst j
    simp [hkk, y, two_mul]
  rw [matrixMutation_apply_signed row B k 1 hi hj (Or.inl rfl)]
  simp [x, y, hi, hj, hkk, (Int.cast_commute (B i k) _).eq, (Int.cast_commute (B i k)⁻ _).eq]

/-- Mutation preserves the cardinal rank of the column span over any ring. -/
theorem cRank_matrixMutation (hkk : B (row k) k = 0) :
    ((matrixMutation row B k).map (Int.castRingHom R)).cRank =
      (B.map (Int.castRingHom R)).cRank := by
  obtain ⟨E, F, h⟩ := exists_linearCombination_matrixMutation (R := R) row B k hkk
  -- Express the two column spans as ranges of their linear combination maps.
  rw [Matrix.cRank, Matrix.cRank, ← Finsupp.range_linearCombination,
    ← Finsupp.range_linearCombination, h, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ F.range]
  exact (Submodule.equivMapOfInjective _ E.injective _).rank_eq.symm

/-- Mutation preserves the finrank of the column span after scalar change to any ring. -/
theorem rank_matrixMutation (hkk : B (row k) k = 0) :
    ((matrixMutation row B k).map (Int.castRingHom R)).rank =
      (B.map (Int.castRingHom R)).rank := by
  rw [← cRank_toNat_eq_rank, ← cRank_toNat_eq_rank, cRank_matrixMutation row B k hkk]

/-- Mutation preserves column independence after scalar change to any ring, including
for infinite row and column types. -/
theorem linearIndependent_col_matrixMutation_iff (hkk : B (row k) k = 0) :
    LinearIndependent R ((matrixMutation row B k).map (Int.castRingHom R)).col ↔
      LinearIndependent R (B.map (Int.castRingHom R)).col := by
  obtain ⟨E, F, h⟩ := exists_linearCombination_matrixMutation (R := R) row B k hkk
  simp only [linearIndependent_iff_injective_finsuppLinearCombination, h]
  simp

end Columns

/-- For a nonsymmetric rank-two exchange matrix, the positive-sign left factor contains
the negative part of the mutable column. -/
example : matrixMutationLeft (Function.Embedding.refl (Fin 2)) !![0, 1; -2, 0] 0 1 =
    !![-1, 0; 2, 1] := by
  decide

/-- The positive-sign right factor contains the positive part of the mutable row. -/
example : matrixMutationRight (Function.Embedding.refl (Fin 2)) !![0, 1; -2, 0] 0 1 =
    !![-1, 1; 0, 1] := by
  decide

/-- The extended rank-one column remains rationally independent after mutation. -/
example : LinearIndependent ℚ
    ((matrixMutation (Fin.castSuccEmb (n := 1)) !![0; 1] 0).map (Int.castRingHom ℚ)).col := by
  rw [linearIndependent_col_matrixMutation_iff _ _ _ (by decide), linearIndependent_unique_iff]
  intro h
  have h1 := congrArg (fun v ↦ v (1 : Fin 2)) h
  norm_num [Matrix.col] at h1

end TauCeti
