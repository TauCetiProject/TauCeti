/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import Mathlib.Algebra.Order.Ring.Defs
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan

/-!
# The non-negative eigenspaces of `ad` of a matrix

For a diagonal matrix `D = diag(d)`, the matrix unit `E i j` is an eigenvector of `ad D` with
eigenvalue `d i - d j`. So the sum of the eigenspaces of `ad D` with non-negative eigenvalue
(`Module.End.nonnegEigenspaces`) consists of the matrices `Z` with `Z i j = 0` whenever `d i < d j`.
If `d` is strictly decreasing these are the upper triangular matrices, and if `d` is decreasing they
are the block upper triangular matrices for the partition of the indices into the fibres of `d`.
For a scalar `D` they are all the matrices.

Transposition exchanges the eigenspaces of `ad X` and `ad (-X)` for a symmetric matrix `X`. So a
symmetric matrix in the sum of the eigenspaces of `ad X` with non-negative eigenvalue commutes with
`X`.

## Main results

* `Matrix.mem_nonnegEigenspaces_ad_diagonal_iff`: the sum for a diagonal matrix.
* `Matrix.IsSymm.commute_of_mem_nonnegEigenspaces_ad`: a symmetric matrix in the sum for a symmetric
  matrix `X` commutes with `X`.
-/

public section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

/-- **The non-negative eigenspaces of `ad (diag(d))`**: their sum consists of the matrices `Z` with
`Z i j = 0` whenever `d i < d j`. -/
@[simp]
theorem mem_nonnegEigenspaces_ad_diagonal_iff {R n : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype n] [DecidableEq n] {d : n → R} {Z : Matrix n n R} :
    Z ∈ (LieAlgebra.ad R (Matrix n n R) (diagonal d)).nonnegEigenspaces ↔
      ∀ i j, d i < d j → Z i j = 0 := by
  constructor
  · intro hZ i j hij
    suffices h : (LieAlgebra.ad R (Matrix n n R) (diagonal d)).nonnegEigenspaces ≤
        LinearMap.ker (entryLinearMap R R i j) from h hZ
    refine End.nonnegEigenspaces_le_iff.2 fun c hc W hW ↦ ?_
    have h := congrArg (fun A : Matrix n n R ↦ A i j) (End.mem_eigenspace_iff.1 hW)
    rw [LieAlgebra.ad_apply, TauCeti.lie_apply_of_mem_diagonalCartan
      (TauCeti.diagonal_mem_diagonalCartan d), diagonal_apply_eq, diagonal_apply_eq,
      Matrix.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by linarith : d i - d j - c < 0).ne
  · intro h
    rw [matrix_eq_sum_single Z]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    rcases lt_or_ge (d i) (d j) with hij | hij
    · rw [h i j hij, single_zero]
      exact zero_mem _
    · refine End.eigenspace_le_nonnegEigenspaces _ (sub_nonneg.2 hij) (End.mem_eigenspace_iff.2 ?_)
      simpa using TauCeti.lie_single_of_mem_diagonalCartan
        (TauCeti.diagonal_mem_diagonalCartan d) i j (Z i j)

/-- If a symmetric matrix `A` lies in the sum of the eigenspaces of `ad X` with non-negative
eigenvalue, for a symmetric `X`, then it commutes with `X`. -/
theorem IsSymm.commute_of_mem_nonnegEigenspaces_ad {R n : Type*} [CommRing R] [IsDomain R]
    [PartialOrder R] [IsOrderedAddMonoid R] [Fintype n] [DecidableEq n] {A X : Matrix n n R}
    (hA : A.IsSymm) (hX : X.IsSymm)
    (h : A ∈ (LieAlgebra.ad R (Matrix n n R) X).nonnegEigenspaces) : Commute A X := by
  -- Transposition exchanges the eigenspaces of `ad X` and `-ad X`.
  have hT : (LieAlgebra.ad R (Matrix n n R) X).nonnegEigenspaces ≤
      (-LieAlgebra.ad R (Matrix n n R) X).nonnegEigenspaces.comap
        (transposeLinearEquiv n n R R).toLinearMap :=
    End.nonnegEigenspaces_le_iff.2 fun c hc W hW ↦
      End.eigenspace_le_nonnegEigenspaces _ hc <| End.mem_eigenspace_iff.2 <| by
        have h1 := congrArg Matrix.transpose (End.mem_eigenspace_iff.1 hW)
        rw [LieAlgebra.ad_apply, Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, hX.eq,
          transpose_smul] at h1
        simpa [Ring.lie_def] using h1
  have h0 := Submodule.mem_inf.2 ⟨h, by simpa [hA.eq] using hT h⟩
  rwa [End.nonnegEigenspaces_inf_nonnegEigenspaces_neg, LinearMap.mem_ker, LieAlgebra.ad_apply,
    ← commute_iff_lie_eq, Commute.symm_iff] at h0

end Matrix
