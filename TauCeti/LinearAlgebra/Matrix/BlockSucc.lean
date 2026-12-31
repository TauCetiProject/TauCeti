/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Data.Fin.Sum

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
* `Matrix.blockSuccMonoidHom`: the same map, bundled as a monoid homomorphism.  When
  `[Nontrivial k]`, it is *not* additive: the last diagonal entry is `1` for every `M`, so
  `blockSucc 0` is not `0`.

## Main results

* `Matrix.submatrix_blockSucc_castSucc`: the upper-left block of the extension is the original
  matrix.
* `Matrix.blockSucc_diagonal`: extending a diagonal matrix appends `1` to its diagonal.
* `Matrix.range_blockSucc`: the range of `Matrix.blockSucc` consists of the matrices whose last row
  and column agree with those of the identity matrix.
* `Matrix.map_blockSucc`: extending a matrix commutes with entrywise maps preserving `0` and `1`.
* `Matrix.transpose_blockSucc` and `Matrix.conjTranspose_blockSucc`: extending a matrix commutes
  with transpose and conjugate transpose.
* `Matrix.blockSucc_mul_diagonal_snoc`: `blockSucc M` commutes with `diagonal (Fin.snoc 1 s)`.
* `Matrix.blockSucc_mulVec`: the extended matrix acts on the first `n` coordinates by `M` and
  fixes the last one.
* `Matrix.trace_blockSucc` and `Matrix.det_blockSucc`: the trace grows by one and the determinant
  is unchanged.
* `Matrix.submatrix_fromBlocks_finSumUnitEquiv_symm`: `blockSucc M` is the block matrix
  `fromBlocks M 0 0 1` on `Fin n ⊕ Unit` reindexed along `TauCeti.finSumUnitEquiv n`.
-/

public section

universe u

namespace Matrix

variable {k : Type u} {n : ℕ}

section ZeroOne

variable [Zero k] [One k]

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

/-- Extending a diagonal matrix appends `1` to its diagonal. -/
@[simp]
theorem blockSucc_diagonal (d : Fin n → k) :
    blockSucc (diagonal d) = diagonal (Fin.snoc d 1) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.diagonal_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

@[simp]
theorem blockSucc_one : blockSucc (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  rw [← diagonal_one, blockSucc_diagonal, ← diagonal_one]
  congr 1
  exact Fin.snoc_init_self (fun _ : Fin (n + 1) => (1 : k))

/-- The image of stabilization consists of matrices whose last row and column
agree with those of the identity matrix. -/
theorem range_blockSucc :
    Set.range (blockSucc (k := k) (n := n)) =
      {M | M (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n)} ∩
      {M | Mᵀ (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n)} := by
  ext M
  constructor
  · rintro ⟨A, rfl⟩
    constructor <;> funext i <;> induction i using Fin.lastCases <;>
      simp [Ne.symm (Fin.castSucc_ne_last _)]
  · rintro ⟨hr, hc⟩
    refine ⟨M.submatrix Fin.castSucc Fin.castSucc, ?_⟩
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simpa using (congrFun hr (Fin.last n)).symm
    · next j => simpa [Ne.symm (Fin.castSucc_ne_last j)] using (congrFun hr j.castSucc).symm
    · next i => simpa [Ne.symm (Fin.castSucc_ne_last i)] using (congrFun hc i.castSucc).symm
    · simp

/-- `Matrix.blockSucc` is injective. -/
theorem blockSucc_injective : Function.Injective (blockSucc (k := k) (n := n)) :=
  Function.LeftInverse.injective (g := fun M => submatrix M Fin.castSucc Fin.castSucc)
    submatrix_blockSucc_castSucc

/-- `blockSucc M` is the block matrix `diag(M, 1)` on `Fin n ⊕ Unit` reindexed along
`TauCeti.finSumUnitEquiv n`. -/
theorem submatrix_fromBlocks_finSumUnitEquiv_symm (M : Matrix (Fin n) (Fin n) k) :
    (fromBlocks M 0 0 (1 : Matrix Unit Unit k)).submatrix (TauCeti.finSumUnitEquiv n).symm
      (TauCeti.finSumUnitEquiv n).symm = blockSucc M := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- Extending a matrix commutes with applying an entrywise function that preserves `0` and `1`. -/
@[simp]
theorem map_blockSucc {l : Type*} [Zero l] [One l] {f : k → l} (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).map f = blockSucc (M.map f) := by
  rw [← submatrix_fromBlocks_finSumUnitEquiv_symm, ← submatrix_fromBlocks_finSumUnitEquiv_symm,
    ← submatrix_map, fromBlocks_map, Matrix.map_zero f h₀, Matrix.map_zero f h₀,
    Matrix.map_one f h₀ h₁]

/-- Extending a matrix commutes with transposing it. -/
@[simp]
theorem transpose_blockSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M)ᵀ = blockSucc Mᵀ := by
  rw [← submatrix_fromBlocks_finSumUnitEquiv_symm, ← submatrix_fromBlocks_finSumUnitEquiv_symm,
    transpose_submatrix, fromBlocks_transpose, transpose_zero, transpose_zero, transpose_one]

end ZeroOne

section AddCommMonoid

variable [AddCommMonoid k] [One k]

/-- Extending a matrix adds `1` to its trace. -/
@[simp]
theorem trace_blockSucc (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M).trace = M.trace + 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_castSucc]

end AddCommMonoid

section NonAssocSemiring

variable [NonAssocSemiring k]

/-- Extending a matrix commutes with taking its conjugate transpose. -/
@[simp]
theorem conjTranspose_blockSucc [StarRing k] (M : Matrix (Fin n) (Fin n) k) :
    (blockSucc M)ᴴ = blockSucc Mᴴ := by
  rw [conjTranspose, transpose_blockSucc, map_blockSucc (star_zero _) (star_one _), conjTranspose]

/-- Extending a product is the product of the extensions. -/
theorem blockSucc_mul (M N : Matrix (Fin n) (Fin n) k) :
    blockSucc (M * N) = blockSucc M * blockSucc N := by
  rw [← submatrix_fromBlocks_finSumUnitEquiv_symm, ← submatrix_fromBlocks_finSumUnitEquiv_symm,
    ← submatrix_fromBlocks_finSumUnitEquiv_symm, submatrix_mul_equiv, fromBlocks_multiply]
  simp

/-- `Matrix.blockSucc M` commutes with the diagonal matrix `diag(1, …, 1, s)` scaling the last
coordinate by `s`. -/
theorem blockSucc_mul_diagonal_snoc (M : Matrix (Fin n) (Fin n) k) (s : k) :
    blockSucc M * diagonal (Fin.snoc 1 s) = diagonal (Fin.snoc 1 s) * blockSucc M := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- The upper-left block embedding of matrices, bundled as a monoid homomorphism. -/
def blockSuccMonoidHom (k : Type u) (n : ℕ) [NonAssocSemiring k] :
    Matrix (Fin n) (Fin n) k →* Matrix (Fin (n + 1)) (Fin (n + 1)) k where
  toFun := blockSucc
  map_one' := blockSucc_one
  map_mul' := blockSucc_mul

@[simp]
theorem blockSuccMonoidHom_apply (M : Matrix (Fin n) (Fin n) k) :
    blockSuccMonoidHom k n M = blockSucc M :=
  (rfl)

/-- The extended matrix acts by `M` on the first `n` coordinates and fixes the last one. -/
@[simp]
theorem blockSucc_mulVec (M : Matrix (Fin n) (Fin n) k) (v : Fin (n + 1) → k) :
    blockSucc M *ᵥ v = Fin.snoc (M *ᵥ Fin.init v) (v (Fin.last n)) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> simp [Matrix.mulVec, dotProduct, Fin.init]

end NonAssocSemiring

section CommRing

variable [CommRing k]

/-- Extending a matrix leaves its determinant unchanged. -/
@[simp]
theorem det_blockSucc (M : Matrix (Fin n) (Fin n) k) : (blockSucc M).det = M.det := by
  rw [← submatrix_fromBlocks_finSumUnitEquiv_symm, det_submatrix_equiv_self,
    det_fromBlocks_zero₂₁, det_one, mul_one]

end CommRing

end Matrix
