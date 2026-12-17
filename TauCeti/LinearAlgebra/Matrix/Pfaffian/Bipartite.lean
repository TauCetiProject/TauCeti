/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Sum
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block
import TauCeti.Order.Sum.Fin

/-!
# The bipartite skew matrix and its Pfaffian

Split `Fin (2 * N)` into the even indices `2 * j` and the odd indices `2 * j + 1`, both labelled
by `j : Fin N` through `TauCeti.finSumFinInterleaveEquiv N`. For `M : Matrix (Fin N) (Fin N) R`,
the matrix `Matrix.bipartiteSkew M` has the entry `M j k` at `(2 * j, 2 * k + 1)`, the entry
`-M j k` at `(2 * k + 1, 2 * j)`, and `0` elsewhere. It is the skew block matrix
`[[0, M], [-Mᵀ, 0]]` with its rows and columns interleaved, so that the two halves alternate
instead of following each other.

This is the shape of the coefficient matrix of a quadratic form in `2N` Majorana operators
`c₀, c₁, …` that only couples the even generators `c_{2j}` to the odd generators `c_{2k+1}`; a
fermionic Hamiltonian with real hopping and pairing amplitudes has this form (Lieb, Schultz and
Mattis, Appendix A).

The main result, `Matrix.pfaffian_bipartiteSkew`, computes its Pfaffian as `det M`, without the
sign `(-1) ^ (N * (N - 1) / 2)` that `Matrix.pfaffian_fromBlocks_offDiagonal` carries for the
block order: interleaving the two halves is the perfect shuffle of `Fin (N + N)`, whose sign
`(-1) ^ N.choose 2` (`TauCeti.sign_finSumFinInterleaveEquiv`) cancels it.

## Main definitions

* `Matrix.bipartiteSkew M`: the skew matrix `[[0, M], [-Mᵀ, 0]]` on interleaved indices.

## Main results

* `Matrix.bipartiteSkew_transpose`: `bipartiteSkew M` is skew-symmetric.
* `Matrix.pfaffian_bipartiteSkew`: `pfaffian (bipartiteSkew M) = det M`.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*, (16) for the off-diagonal
  block form in block order.
* E. Lieb, T. Schultz and D. Mattis, *Two soluble models of an antiferromagnetic chain*,
  Annals of Physics 16 (1961), Appendix A.
-/

public section

open TauCeti

namespace Matrix

variable {N : ℕ} {R : Type*}

section Defs

variable [Zero R] [Neg R]

/-- The **bipartite skew matrix** of `M : Matrix (Fin N) (Fin N) R`: the `2N × 2N` matrix with
`M j k` at `(2 * j, 2 * k + 1)`, `-M j k` at `(2 * k + 1, 2 * j)`, and `0` elsewhere. It is the
block matrix `[[0, M], [-Mᵀ, 0]]` reindexed along `TauCeti.finSumFinInterleaveEquiv N`, which
sends the left copy of `Fin N` to the even and the right copy to the odd indices. -/
def bipartiteSkew (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin (2 * N)) (Fin (2 * N)) R :=
  (fromBlocks 0 M (-Mᵀ) 0).submatrix (finSumFinInterleaveEquiv N).symm
    (finSumFinInterleaveEquiv N).symm

/-- On the interleaved indices, `bipartiteSkew M` is the block matrix `[[0, M], [-Mᵀ, 0]]`. -/
@[simp]
theorem submatrix_bipartiteSkew (M : Matrix (Fin N) (Fin N) R) :
    (bipartiteSkew M).submatrix (finSumFinInterleaveEquiv N) (finSumFinInterleaveEquiv N) =
      fromBlocks 0 M (-Mᵀ) 0 := by
  simp [bipartiteSkew, submatrix_submatrix]

/-- Two even indices: the entry is `0`. -/
@[simp]
theorem bipartiteSkew_apply_inl_inl (M : Matrix (Fin N) (Fin N) R) (j k : Fin N) :
    bipartiteSkew M (finSumFinInterleaveEquiv N (.inl j)) (finSumFinInterleaveEquiv N (.inl k)) =
      0 := by
  simp [bipartiteSkew]

/-- An even row `2 * j` and an odd column `2 * k + 1`: the entry is `M j k`. -/
@[simp]
theorem bipartiteSkew_apply_inl_inr (M : Matrix (Fin N) (Fin N) R) (j k : Fin N) :
    bipartiteSkew M (finSumFinInterleaveEquiv N (.inl j)) (finSumFinInterleaveEquiv N (.inr k)) =
      M j k := by
  simp [bipartiteSkew]

/-- An odd row `2 * j + 1` and an even column `2 * k`: the entry is `-M k j`. -/
@[simp]
theorem bipartiteSkew_apply_inr_inl (M : Matrix (Fin N) (Fin N) R) (j k : Fin N) :
    bipartiteSkew M (finSumFinInterleaveEquiv N (.inr j)) (finSumFinInterleaveEquiv N (.inl k)) =
      -M k j := by
  simp [bipartiteSkew]

/-- Two odd indices: the entry is `0`. -/
@[simp]
theorem bipartiteSkew_apply_inr_inr (M : Matrix (Fin N) (Fin N) R) (j k : Fin N) :
    bipartiteSkew M (finSumFinInterleaveEquiv N (.inr j)) (finSumFinInterleaveEquiv N (.inr k)) =
      0 := by
  simp [bipartiteSkew]

end Defs

/-- Two matrices indexed by `Fin (2 * N)` are equal once they agree after reindexing along
`TauCeti.finSumFinInterleaveEquiv N`, that is, on the four blocks of even and odd indices. -/
private theorem ext_of_submatrix_finSumFinInterleaveEquiv
    {A B : Matrix (Fin (2 * N)) (Fin (2 * N)) R}
    (h : A.submatrix (finSumFinInterleaveEquiv N) (finSumFinInterleaveEquiv N) =
      B.submatrix (finSumFinInterleaveEquiv N) (finSumFinInterleaveEquiv N)) :
    A = B :=
  submatrix_injective (finSumFinInterleaveEquiv N).surjective
    (finSumFinInterleaveEquiv N).surjective h

/-- The bipartite skew matrix is skew-symmetric. -/
@[simp]
theorem bipartiteSkew_transpose [SubtractionMonoid R] (M : Matrix (Fin N) (Fin N) R) :
    (bipartiteSkew M)ᵀ = -bipartiteSkew M :=
  ext_of_submatrix_finSumFinInterleaveEquiv <| by ext (j | j) (k | k) <;> simp

@[simp]
theorem bipartiteSkew_zero [NegZeroClass R] :
    bipartiteSkew (0 : Matrix (Fin N) (Fin N) R) = 0 :=
  ext_of_submatrix_finSumFinInterleaveEquiv <| by ext (j | j) (k | k) <;> simp

@[simp]
theorem bipartiteSkew_neg [SubtractionMonoid R] (M : Matrix (Fin N) (Fin N) R) :
    bipartiteSkew (-M) = -bipartiteSkew M :=
  ext_of_submatrix_finSumFinInterleaveEquiv <| by ext (j | j) (k | k) <;> simp

@[simp]
theorem bipartiteSkew_add [SubtractionCommMonoid R] (M M' : Matrix (Fin N) (Fin N) R) :
    bipartiteSkew (M + M') = bipartiteSkew M + bipartiteSkew M' :=
  ext_of_submatrix_finSumFinInterleaveEquiv <| by ext (j | j) (k | k) <;> simp [add_comm]

@[simp]
theorem bipartiteSkew_sub [SubtractionCommMonoid R] (M M' : Matrix (Fin N) (Fin N) R) :
    bipartiteSkew (M - M') = bipartiteSkew M - bipartiteSkew M' :=
  ext_of_submatrix_finSumFinInterleaveEquiv <| by
    ext (j | j) (k | k) <;> simp [sub_eq_add_neg, add_comm]

@[simp]
theorem bipartiteSkew_smul {S : Type*} [Monoid S] [AddGroup R] [DistribMulAction S R] (s : S)
    (M : Matrix (Fin N) (Fin N) R) :
    bipartiteSkew (s • M) = s • bipartiteSkew M :=
  ext_of_submatrix_finSumFinInterleaveEquiv <| by ext (j | j) (k | k) <;> simp

/-- An entrywise map preserving `0` and negation commutes with `bipartiteSkew`. -/
theorem bipartiteSkew_map {S : Type*} [Zero R] [Neg R] [Zero S] [Neg S] (f : R → S)
    (h₀ : f 0 = 0) (hneg : ∀ a, f (-a) = -f a) (M : Matrix (Fin N) (Fin N) R) :
    (bipartiteSkew M).map f = bipartiteSkew (M.map f) :=
  ext_of_submatrix_finSumFinInterleaveEquiv <| by ext (j | j) (k | k) <;> simp [h₀, hneg]

/-- **The Pfaffian of the bipartite skew matrix** is the determinant of its block `M`, with no
sign: in block order the Pfaffian of `[[0, M], [-Mᵀ, 0]]` is `(-1) ^ (N * (N - 1) / 2) * det M`
(`Matrix.pfaffian_fromBlocks_offDiagonal`), and the interleaved order removes this sign. -/
@[simp]
theorem pfaffian_bipartiteSkew [CommRing R] (M : Matrix (Fin N) (Fin N) R) :
    (bipartiteSkew M).pfaffian = M.det := by
  let E := finSumFinInterleaveEquiv N
  let h : 2 * N = N + N := Nat.two_mul N
  -- `σ` sends the interleaved position of an index to its position in block order.
  let σ : Equiv.Perm (Fin (2 * N)) := (E.symm.trans finSumFinEquiv).trans (finCongr h).symm
  have hσ : Equiv.Perm.sign σ = (-1) ^ N.choose 2 := by
    rw [← sign_finSumFinInterleaveEquiv N, ← Equiv.Perm.sign_symm,
      ← Equiv.Perm.sign_symm_trans_trans _ (finCongr h).symm]
    exact congrArg _ (Equiv.ext fun i ↦ by simp [σ, E])
  -- In block order, `bipartiteSkew M` is the lexicographic block matrix `[[0, M], [-Mᵀ, 0]]`.
  let o : Fin (2 * N) ≃o Fin N ⊕ₗ Fin N :=
    (Fin.castOrderIso h).trans (OrderIso.finSumFinLex N N).symm
  have hP : (bipartiteSkew M).submatrix σ.symm σ.symm =
      ((fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex).submatrix o o := by
    ext i j
    simp [σ, o, E, bipartiteSkew]
  have hskew (i j : Fin (2 * N)) (_ : i ≠ j) :
      (bipartiteSkew M).submatrix σ.symm σ.symm j i =
        -(bipartiteSkew M).submatrix σ.symm σ.symm i j := by
    simpa using congrFun₂ (bipartiteSkew_transpose M) (σ.symm i) (σ.symm j)
  calc (bipartiteSkew M).pfaffian
      = (((bipartiteSkew M).submatrix σ.symm σ.symm).submatrix σ σ).pfaffian := by
        simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    _ = ((σ.sign : ℤ) : R) * ((-1) ^ N.choose 2 * M.det) := by
        rw [pfaffian_submatrix_perm _ σ hskew, hP, pfaffian_submatrix_orderIso,
          pfaffian_fromBlocks_offDiagonal, Fintype.card_fin, ← Nat.choose_two_right]
    _ = M.det := by
        rw [hσ, ← mul_assoc]
        norm_num [← pow_add, ← two_mul, pow_mul]

end Matrix
