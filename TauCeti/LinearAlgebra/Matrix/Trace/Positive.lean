/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Positive diagonal-weighted matrix traces

Nonnegative diagonal weights give a positive functional on matrices. Strictly positive weights
make this functional faithful on squares, including for rectangular matrices. These facts allow
finite matrix representations with nonuniform weights to detect null vectors of trace forms.
Without weights, `Matrix.trace_mul_conjTranspose_self_pos` gives `0 < tr(A Aᴴ)` for `A ≠ 0`, and
`Matrix.trace_mul_transpose_pos` gives `0 < (X * Xᵀ).trace` over a strictly ordered ring.
The weighted trace itself is `Matrix.trace_mul_diagonal`: `tr(A diag(d)) = ∑ i, A i i * d i`.
-/

public section

namespace Matrix

/-- The trace of a matrix weighted by a diagonal matrix on the right:
`tr (A * diagonal d) = ∑ i, A i i * d i`. -/
theorem trace_mul_diagonal {R n : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (d : n → R) :
    (A * diagonal d).trace = ∑ i, A i i * d i := by
  simp only [trace, diag, mul_diagonal]

/-- `tr(A Aᴴ)` is positive for a nonzero matrix `A` over a star-ordered ring with a proper star. -/
theorem trace_mul_conjTranspose_self_pos {R m n : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [IsProperStar R] [Fintype m] [Fintype n] {A : Matrix m n R}
    (hA : A ≠ 0) : 0 < (A * Aᴴ).trace :=
  (posSemidef_self_mul_conjTranspose A).trace_nonneg.lt_of_ne'
    (trace_mul_conjTranspose_self_eq_zero_iff.not.2 hA)

section

variable {R m n : Type*} [Ring R] [PartialOrder R] [StarRing R] [IsOrderedRing R]
  [Fintype m] [Fintype n] [DecidableEq n]

/-- A nonnegative diagonal weighting of the trace is nonnegative on positive-semidefinite
matrices. The weighted product itself need not be Hermitian. -/
theorem PosSemidef.trace_diagonal_mul_nonneg {A : Matrix n n R} (hA : A.PosSemidef)
    {w : n → R} (hw : ∀ i, 0 ≤ w i) : 0 ≤ (diagonal w * A).trace := by
  classical
  simpa only [trace, diag_apply, diagonal_mul] using
    Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hw i) (hA.diag_nonneg (i := i)))

/-- Strictly positive diagonal weights give a faithful trace on matrix squares. -/
@[simp↓]
theorem trace_diagonal_mul_conjTranspose_mul_self_eq_zero_iff
    [StarOrderedRing R] [IsProperStar R] [NoZeroDivisors R] {w : n → R}
    (hw : ∀ i, 0 < w i) (A : Matrix m n R) :
    (diagonal w * (Aᴴ * A)).trace = 0 ↔ A = 0 := by
  classical
  constructor
  · intro h
    have hA := posSemidef_conjTranspose_mul_self A
    have hsum : ∑ i, w i * (Aᴴ * A) i i = 0 := by
      simpa [trace, diagonal_mul] using h
    have hdiag (i : n) : (Aᴴ * A) i i = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_nonneg (hw j).le (hA.diag_nonneg (i := j)))).mp hsum i
        (Finset.mem_univ i)
      exact (mul_eq_zero.mp hi).resolve_left (hw i).ne'
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp (by simp [trace, hdiag])
  · rintro rfl
    simp

end

/-- The trace of `X * Xᵀ` is strictly positive for any nonzero matrix `X` over a strictly ordered
ring. -/
theorem trace_mul_transpose_pos {K m n : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype m] [Fintype n] {X : Matrix m n K} (hX : X ≠ 0) :
    0 < (X * Xᵀ).trace := by
  have hnonneg : 0 ≤ (X * Xᵀ).trace := by
    simpa only [transpose_transpose] using trace_transpose_mul_self_nonneg Xᵀ
  have hne : (X * Xᵀ).trace ≠ 0 := fun h ↦
    hX <| transpose_eq_zero.mp <| trace_transpose_mul_self_eq_zero_iff.mp <| by
      simpa only [transpose_transpose] using h
  exact lt_of_le_of_ne hnonneg hne.symm

end Matrix
