/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace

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
* `Matrix.blockSucc_mul_diagonal_snoc`: `blockSucc M` commutes with `diagonal (Fin.snoc 1 s)`.
* `Matrix.trace_blockSucc` and `Matrix.det_blockSucc`: the trace grows by one and the determinant
  is unchanged.
* `Matrix.det_submatrix_finRotate_blockSucc_mul`: when the last row of `y` vanishes beyond column
  `0`, the leading `(h' + 1)`-minor of `permMatrix (finRotate (N + 1)).symm * (blockSucc xᵀ * y)`
  factors as `y (Fin.last N) 0` times the leading `h'`-minor of
  `(permMatrix (finRotate N).symm)ᵀ * (y_topᵀ * x)`.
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

/-- `Matrix.blockSucc M` commutes with the diagonal matrix `diag(1, …, 1, s)` scaling the last
coordinate by `s`. -/
theorem blockSucc_mul_diagonal_snoc (M : Matrix (Fin n) (Fin n) k) (s : k) :
    blockSucc M * diagonal (Fin.snoc 1 s) = diagonal (Fin.snoc 1 s) * blockSucc M := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp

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

/-- When the last row of `y` vanishes beyond column `0`, the leading `(h' + 1)`-minor of
`Equiv.Perm.permMatrix k (finRotate (N + 1)).symm * (blockSucc xᵀ * y)` equals
`y (Fin.last N) ⟨0, hn⟩` times the leading `h'`-minor of
`(Equiv.Perm.permMatrix k (finRotate N).symm)ᵀ *`
`((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x)`. -/
theorem det_submatrix_finRotate_blockSucc_mul {N n h' : ℕ} (hNn : N ≤ n) (hn : 0 < n) (hh' : h' < N)
    (x : Matrix (Fin N) (Fin N) k) (y : Matrix (Fin (N + 1)) (Fin n) k)
    (hy : ∀ j : Fin n, 0 < (j : ℕ) → y (Fin.last N) j = 0) :
    ((Equiv.Perm.permMatrix k (finRotate (N + 1)).symm * (blockSucc xᵀ * y)).submatrix
      (fun a : Fin (h' + 1) ↦ ⟨a.val, by omega⟩) (fun b : Fin (h' + 1) ↦ ⟨b.val, by omega⟩)).det =
      y (Fin.last N) ⟨0, hn⟩ *
        (((Equiv.Perm.permMatrix k (finRotate N).symm)ᵀ *
            ((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x)).submatrix
          (fun a : Fin h' ↦ ⟨a.val, by omega⟩) (fun b : Fin h' ↦ ⟨b.val, by omega⟩)).det := by
  set M : Matrix (Fin (h' + 1)) (Fin (h' + 1)) k :=
    (Equiv.Perm.permMatrix k (finRotate (N + 1)).symm * (blockSucc xᵀ * y)).submatrix
      (fun a : Fin (h' + 1) ↦ ⟨a.val, by omega⟩) (fun b : Fin (h' + 1) ↦ ⟨b.val, by omega⟩)
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hrot0 : (finRotate (N + 1)).symm 0 = Fin.last N := by
    rw [Equiv.symm_apply_eq]; simp
  have hrow0 (b : Fin (h' + 1)) : M 0 b = y (Fin.last N) ⟨b.val, by omega⟩ := by
    simp [M, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply,
      -finRotate_symm_apply, hrot0, Fin.sum_univ_castSucc]
  have hzero (b : Fin h') : M 0 b.succ = 0 := by
    rw [hrow0, hy ⟨b.succ.val, by omega⟩ (Nat.succ_pos _)]
  simp only [hzero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, hrow0]
  congr 1; rw [← det_transpose]; congr 1; ext a b
  have hrot1 : (finRotate (N + 1)).symm ⟨b.val + 1, by omega⟩ = Fin.castSucc ⟨b.val, by omega⟩ := by
    rw [Equiv.symm_apply_eq]; ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last _).ne]; simp
  have hrot2 : finRotate N ⟨a.val, by omega⟩ = ⟨a.val + 1, by omega⟩ := by
    cases N with
    | zero => omega
    | succ m =>
      have hne : (⟨a.val, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      ext; rw [coe_finRotate_of_ne_last hne]
  have hhc (c : Fin N) : (finRotate N).symm c = ⟨a.val, by omega⟩ ↔ c = ⟨a.val + 1, by omega⟩ := by
    rw [Equiv.symm_apply_eq, hrot2, eq_comm]
  simp only [M, transpose_apply, submatrix_apply, Matrix.mul_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.succAbove_zero,
    Fin.val_succ, hrot1, Fin.sum_univ_castSucc, blockSucc_castSucc_castSucc,
    blockSucc_castSucc_last, zero_mul, add_zero, hhc, Finset.sum_ite_eq', Fin.castLE_mk]
  exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

end CommRing

end Matrix
