/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Reordered columns of a matrix

Let `g ∈ GL_m(R)` and `e : q ⊕ n → m`. If the columns of `g` reordered by `e` are the columns `F`
multiplied on the right by `diag(x, 1)` for some `x ∈ GL_q(R)`, then `g⁻¹ F` is the permutation
matrix of `e` (the columns of `1` reordered by `e`) followed by `diag(x⁻¹, 1)`
(`Matrix.inv_mul_eq_submatrix_one_mul_fromBlocks`).

For a bijection `e : q ⊕ n ≃ m`, a matrix `G` with columns indexed by `m` sends the vector with
coordinates `0` on `q` and `w` on `n`, read along `e`, to `G_n w`, where `G_n` is the block of the
columns of `G` indexed by `n` through `e` (`Matrix.mulVec_sumElim_zero_comp_symm`). If the columns
of `G` reordered by `e` are `(A, B) · diag(X, 1)`, that block is `B`
(`Matrix.submatrix_comp_inr_eq_of_fromCols_mul_fromBlocks`).

## References

`Matrix.mulVec_sumElim_zero_comp_symm` and
`Matrix.submatrix_comp_inr_eq_of_fromCols_mul_fromBlocks` split a block matrix computation in
`src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace Matrix

/-- If the columns of `g ∈ GL_m(R)`, reordered by `e`, are `F diag(x, 1)`, then `g⁻¹ F` is the
permutation matrix of `e` followed by `diag(x⁻¹, 1)`. -/
theorem inv_mul_eq_submatrix_one_mul_fromBlocks {R m q n : Type*} [Semiring R] [Fintype m]
    [DecidableEq m] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n] (g : GL m R)
    (x : GL q R) {F : Matrix m (q ⊕ n) R} {e : q ⊕ n → m}
    (hg : (g : Matrix m m R).submatrix id e = F * fromBlocks (x : Matrix q q R) 0 0 1) :
    (↑g⁻¹ : Matrix m m R) * F =
      (1 : Matrix m m R).submatrix id e * fromBlocks (↑x⁻¹ : Matrix q q R) 0 0 1 := by
  have hx : fromBlocks (x : Matrix q q R) 0 0 (1 : Matrix n n R) *
      fromBlocks (↑x⁻¹ : Matrix q q R) 0 0 1 = 1 := by
    simp [fromBlocks_multiply]
  rw [← Matrix.mul_one F, ← hx, ← Matrix.mul_assoc F, ← hg, ← Matrix.mul_assoc,
    ← submatrix_id_id (↑g⁻¹ : Matrix m m R), ← submatrix_mul _ _ id id e Function.bijective_id,
    Units.inv_mul]

/-- For a bijection `e : q ⊕ n ≃ m`, a matrix `G` sends the vector with coordinates `0` on `q` and
`w` on `n`, read along `e`, to `G_n w`, where `G_n` is the block of the columns of `G` indexed by
`n` through `e`. -/
theorem mulVec_sumElim_zero_comp_symm {R l m q n : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype m] [Fintype n] (G : Matrix l m R) (e : q ⊕ n ≃ m) (w : n → R) :
    G *ᵥ (Sum.elim 0 w ∘ e.symm) = G.submatrix id (e ∘ Sum.inr) *ᵥ w := by
  have : Finite q := .of_injective _ (e.injective.comp Sum.inl_injective)
  have := Fintype.ofFinite q
  ext i
  rw [mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp [mulVec, dotProduct]

/-- If the columns of `G`, reordered by `e : q ⊕ n → m'`, are `(A, B) · diag(X, 1)`, then the
columns of `G` indexed by `n` through `e` are `B`. -/
theorem submatrix_comp_inr_eq_of_fromCols_mul_fromBlocks {R m m' q n : Type*} [Semiring R]
    [Fintype q] [Fintype n] [DecidableEq n] {A : Matrix m q R} {B : Matrix m n R}
    {X : Matrix q q R} {G : Matrix m m' R} {e : q ⊕ n → m'}
    (h : fromCols A B * fromBlocks X 0 0 1 = G.submatrix id e) :
    G.submatrix id (e ∘ Sum.inr) = B := by
  have h' := congrArg toCols₂ h
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, Matrix.mul_one,
    toCols₂_fromCols] at h'
  exact h'.symm

end Matrix
