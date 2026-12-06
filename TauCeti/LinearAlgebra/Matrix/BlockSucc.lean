/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Placing a square matrix in the upper-left block of the next size

A square matrix of size `n` becomes one of size `n + 1` by putting it in the upper-left block and
filling the last row and column with those of the identity matrix.  This file builds that map,
`Matrix.blockSucc`, and shows it is multiplicative, unital and injective, and that it leaves the
determinant unchanged while adding `1` to the trace.

The construction is written with `Fin.snoc` rather than as `Matrix.fromBlocks M 0 0 1` reindexed
along `finSumFinEquiv`, because `Fin (n + 1)` is the index type the general linear groups and their
standard representations are stated over: a `Fin n ⊕ Fin 1` presentation would have to be
reindexed away again at once.

`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/Block/Succ.lean` deduces from this the **block
inclusion** `TauCeti.glBlockSucc : GL (Fin n) k →* GL (Fin (n + 1)) k`, the embedding that fixes
the last basis vector.

## Main definitions

* `Matrix.blockSucc`: a square matrix placed in the upper-left block of the next size, with the
  last row and column of the identity matrix.
* `Matrix.blockSuccMonoidHom`: the same map, bundled as a monoid homomorphism.  It is *not*
  additive: the last diagonal entry is `1` for every `M`, so `blockSucc 0` is not `0`.

## Main results

* `Matrix.submatrix_blockSucc_castSucc`: the upper-left block of the extension is the original
  matrix.
* `Matrix.map_blockSucc`: extending a matrix commutes with ring homomorphisms of its entries.
* `Matrix.blockSucc_mulVec`: the extended matrix acts on the first `n` coordinates by `M` and
  fixes the last one.
* `Matrix.transpose_blockSucc`: extending a matrix commutes with transposing it, the last row and
  column of the identity matrix being exchanged with each other.
* `Matrix.conjTranspose_blockSucc`: the same for the conjugate transpose.
* `Matrix.trace_blockSucc` and `Matrix.det_blockSucc`: the trace grows by one and the determinant
  is unchanged.
* `Matrix.exists_lowerTriangular_upperTriangular_decomp`: infinitesimal triangular decomposition
  for `Matrix.blockSucc`.
-/

public section

universe u

namespace Matrix

variable {k : Type u} {n : ℕ}

section Semiring

variable [Semiring k]

/-- A square matrix of size `n`, placed in the upper-left block of a square matrix of size `n + 1`
whose last row and column are those of the identity matrix. -/
def blockSucc (M : Matrix (Fin n) (Fin n) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  .of (Fin.snoc (fun i => Fin.snoc (M i) 0) (Fin.snoc 0 1))

@[simp]
theorem blockSucc_castSucc_castSucc (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    blockSucc M i.castSucc j.castSucc = M i j := by
  simp [blockSucc]

@[simp]
theorem blockSucc_castSucc_last (M : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    blockSucc M i.castSucc (Fin.last n) = 0 := by
  simp [blockSucc]

@[simp]
theorem blockSucc_last_castSucc (M : Matrix (Fin n) (Fin n) k) (j : Fin n) :
    blockSucc M (Fin.last n) j.castSucc = 0 := by
  simp [blockSucc]

@[simp]
theorem blockSucc_last_last (M : Matrix (Fin n) (Fin n) k) :
    blockSucc M (Fin.last n) (Fin.last n) = 1 := by
  simp [blockSucc]

/-- The upper-left block of the extension of a matrix is the matrix itself. -/
@[simp]
theorem submatrix_blockSucc_castSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).submatrix Fin.castSucc Fin.castSucc = M := by
  ext i j
  simp

@[simp]
theorem blockSucc_one : blockSucc (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [(Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last i).ne]
    | cast j => simp [Matrix.one_apply, Fin.castSucc_inj]

/-- **Extending a matrix commutes with applying a ring homomorphism to its entries**, since the
new entries `0` and `1` are preserved. -/
@[simp]
theorem map_blockSucc {l : Type*} [Semiring l] {F : Type*} [FunLike F k l] [RingHomClass F k l]
    (f : F) (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).map f = blockSucc (M.map f) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- **Extending a matrix commutes with transposing it**: the last row and the last column of
`Matrix.blockSucc M` are those of the identity matrix, so transposing exchanges them with each
other and transposes the upper-left block.  This is what carries orthogonality of a matrix to
orthogonality of its extension. -/
@[simp]
theorem transpose_blockSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M)ᵀ = blockSucc Mᵀ := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Extending a matrix commutes with taking its conjugate transpose, the last row and column being
those of the identity matrix.  This carries the contravariance of the conjugate transpose along the
block inclusion. -/
@[simp]
theorem conjTranspose_blockSucc [StarRing k] (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M)ᴴ = blockSucc Mᴴ := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Extending a product is the product of the extensions: the last row and column of
`Matrix.blockSucc M` are those of the identity matrix, so the extra index contributes only its own
diagonal entry.  This is what makes `Matrix.blockSuccMonoidHom` and hence the block inclusion
`TauCeti.glBlockSucc` multiplicative. -/
theorem blockSucc_mul (M N : Matrix (Fin n) (Fin n) k) :
    blockSucc (M * N) = blockSucc M * blockSucc N := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [Matrix.mul_apply]

/-- The upper-left block embedding of matrices, bundled as a monoid homomorphism.  It is unital
because the last row and column of `Matrix.blockSucc M` are those of the identity matrix, and for
the same reason it is not additive. -/
def blockSuccMonoidHom (k : Type u) (n : ℕ) [Semiring k] :
    Matrix (Fin n) (Fin n) k →* Matrix (Fin (n + 1)) (Fin (n + 1)) k where
  toFun := blockSucc
  map_one' := blockSucc_one
  map_mul' := blockSucc_mul

@[simp]
theorem blockSuccMonoidHom_apply (M : Matrix (Fin n) (Fin n) k) :
    blockSuccMonoidHom k n M = blockSucc M :=
  (rfl)

/-- Extending a matrix loses no information: `Matrix.blockSucc` is injective, because the
upper-left block of `Matrix.blockSucc M` is `M`.  Use it to transfer an equation between extended
matrices back to the original size; `TauCeti.glBlockSucc_injective` is the group-level form. -/
theorem blockSucc_injective : Function.Injective (blockSucc (k := k) (n := n)) := by
  intro M N h
  ext i j
  simpa using congrArg (fun A => A i.castSucc j.castSucc) h

/-- The extended matrix acts by `M` on the first `n` coordinates and fixes the last one. -/
@[simp]
theorem blockSucc_mulVec (M : Matrix (Fin n) (Fin n) k) (v : Fin (n + 1) → k) :
    blockSucc M *ᵥ v = Fin.snoc (M *ᵥ Fin.init v) (v (Fin.last n)) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Matrix.mulVec, dotProduct, Fin.init]

/-- Extending a matrix adds `1` to its trace: the new diagonal entry is the last diagonal entry of
the identity matrix. -/
@[simp]
theorem trace_blockSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).trace = M.trace + 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_castSucc]

end Semiring

section CommRing

variable [CommRing k]

/-- Extending a matrix leaves its determinant unchanged, so it takes matrices of determinant `1`
to matrices of determinant `1`. -/
@[simp]
theorem det_blockSucc (M : Matrix (Fin n) (Fin n) k) : (blockSucc M).det = M.det := by
  have hsub : (blockSucc M).submatrix (Fin.last n).succAbove (Fin.last n).succAbove = M := by
    ext i j
    simp
  rw [Matrix.det_succ_row _ (Fin.last n),
    Finset.sum_eq_single (Fin.last n) (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [hsub, blockSucc_last_last, mul_one, Fin.val_last,
      Even.neg_one_pow (⟨n, rfl⟩ : Even (n + n)), one_mul]
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    simp

end CommRing

/-- Over any commutative ring `R`, there exist a matrix `u` and an `R`-linear map `U` on
`(n + 1) × (n + 1)` matrices such that for every `M`, `1 + U M` is upper triangular and
`u + (M - u * U M) = blockSucc ((1 + M - U M).submatrix Fin.castSucc Fin.castSucc) * u`, where
`(1 + M - U M).submatrix Fin.castSucc Fin.castSucc` is lower triangular. -/
theorem exists_lowerTriangular_upperTriangular_decomp (R : Type*) [CommRing R] (n : ℕ) :
    ∃ (u : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      (∀ M, ((1 + M - U M).submatrix Fin.castSucc Fin.castSucc)ᵀ.BlockTriangular id ∧
        u + (M - u * U M) =
          blockSucc ((1 + M - U M).submatrix Fin.castSucc Fin.castSucc) * u) ∧
      ∀ M, (1 + U M).BlockTriangular id := by
  let u : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun a c ↦ if a = Fin.last n ∨ a = c then 1 else 0
  let U₀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun a c ↦
      (if a < c then M a c else 0) +
        if a = c then M (Fin.last n) c - ∑ d with d < c, M d c else 0
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    { toFun := U₀
      map_add' := fun M₁ M₂ ↦ by
        ext a c; simp only [U₀, of_apply, Matrix.add_apply, Finset.sum_add_distrib]
        by_cases h1 : a < c <;> by_cases h2 : a = c <;> simp [h1, h2] <;> ring
      map_smul' := fun r M ↦ by
        ext a c
        simp only [U₀, of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        by_cases h1 : a < c <;> by_cases h2 : a = c <;> simp [h1, h2] <;> ring }
  refine ⟨u, U, fun M ↦ ⟨fun i j hlt ↦ ?_, ?_⟩, fun M a c hlt ↦ ?_⟩
  · have hlt' : j < i := hlt
    simp [U, U₀, hlt', ne_of_lt hlt']
  · ext a c
    have huU : (u * U M) a c = if a = Fin.last n then M (Fin.last n) c else U M a c := by
      rw [Matrix.mul_apply]
      by_cases ha : a = Fin.last n
      · subst ha
        have hsum : ∑ d : Fin (n + 1), U M d c = M (Fin.last n) c := by
          simp only [U, LinearMap.coe_mk, AddHom.coe_mk, U₀, of_apply, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]; ring
        simpa [u] using hsum
      · simp [u, ha]
    simp only [Matrix.add_apply, Matrix.sub_apply, huU]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction a using Fin.lastCases with
    | last => simp [u]
    | cast i =>
      simp only [Fin.castSucc_ne_last, ↓reduceIte, blockSucc_castSucc_castSucc,
        blockSucc_castSucc_last, zero_mul, add_zero, submatrix_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.one_apply]
      induction c using Fin.lastCases with
      | last => simp [u, U, U₀, Fin.castSucc_lt_last i, Fin.castSucc_ne_last]
      | cast j => simp [u, Fin.castSucc_ne_last]; ring
  · have hlt' : c < a := hlt
    simp [U, U₀, ne_of_gt hlt', not_lt_of_gt hlt']

end Matrix
