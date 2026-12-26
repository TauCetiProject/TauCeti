/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Positive diagonal-weighted matrix traces

Nonnegative diagonal weights give a positive functional on matrices. Strictly positive weights
make this functional faithful on squares, including for rectangular matrices. These facts allow
finite matrix representations with nonuniform weights to detect null vectors of trace forms.
Without weights, `Matrix.trace_mul_conjTranspose_self_pos` gives `0 < tr(A Aᴴ)` for `A ≠ 0`, and
`Matrix.trace_mul_transpose_pos` gives `0 < (X * Xᵀ).trace` over a strictly ordered ring. So the
trace form `tr (X Y)` is positive definite on symmetric matrices
(`Matrix.IsSymm.trace_mul_self_pos`) and negative definite on skew-symmetric ones
(`Matrix.trace_mul_self_neg_of_transpose_eq_neg`); the two are orthogonal for it by
`Matrix.IsSymm.trace_transpose_mul_eq_zero`. Positivity on symmetric matrices gives the sign of an
eigenvalue: if a nonzero `X` is an eigenvector of the commutator with some matrix, for a nonzero
eigenvalue, then an eigenvalue of `X` for the commutator with `X * Xᵀ - Xᵀ * X` is positive
(`Matrix.pos_of_commutator_mul_transpose_sub_eq_smul`).

Over a possibly noncommutative ring `D` with involution, an additive functional `τ` with
`τ (a * star a) > 0` for every nonzero `a` makes `τ ∘ trace` positive on `x * xᴴ` for every nonzero
matrix `x` (`Matrix.map_trace_mul_conjTranspose_self_pos`). If `τ` is moreover cyclic, then
`τ (trace (g * x * xᴴ))` is the sum over the columns `v` of `x` of the Hermitian form
`τ (vᴴ g v)` (`Matrix.map_trace_mul_mul_conjTranspose`).
-/

public section

namespace Matrix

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

/-- The trace form `tr (X Y)` is positive definite on symmetric matrices over a strictly ordered
ring. -/
theorem IsSymm.trace_mul_self_pos {K m : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype m] {X : Matrix m m K} (hX : X.IsSymm) (h0 : X ≠ 0) : 0 < (X * X).trace := by
  have h := trace_mul_transpose_pos h0
  rwa [hX.eq] at h

/-- Let `X` be a nonzero eigenvector of the commutator with some matrix `H`, for an eigenvalue
`d ≠ 0`. If `X` is also an eigenvector of the commutator with `X * Xᵀ - Xᵀ * X`, for an eigenvalue
`c`, then `c > 0`. So a nonzero linear form `μ` on a space of matrices, with a nonzero `X`
satisfying `H * X - X * H = μ H • X` for all `H` in the space, is positive at `X * Xᵀ - Xᵀ * X`
when this matrix lies in the space. -/
theorem pos_of_commutator_mul_transpose_sub_eq_smul {K m : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] {H X : Matrix m m K} {c d : K} (hX : X ≠ 0) (hd : d ≠ 0)
    (hH : H * X - X * H = d • X)
    (hc : (X * Xᵀ - Xᵀ * X) * X - X * (X * Xᵀ - Xᵀ * X) = c • X) : 0 < c := by
  have hpos := trace_mul_transpose_pos hX
  have hT : X * Xᵀ - Xᵀ * X ≠ 0 := by
    intro h0
    have h := trace_commutator_mul_of_commutator_eq_smul hH Xᵀ
    rw [h0, Matrix.zero_mul, trace_zero] at h
    exact mul_ne_zero hd hpos.ne' h.symm
  have h := ((isSymm_mul_transpose_self X).sub (isSymm_transpose_mul_self X)).trace_mul_self_pos hT
  rw [trace_commutator_mul_of_commutator_eq_smul hc] at h
  exact pos_of_mul_pos_left h hpos.le

/-- The trace form `tr (X Y)` is negative definite on skew-symmetric matrices over a strictly
ordered ring. -/
theorem trace_mul_self_neg_of_transpose_eq_neg {K m : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] {X : Matrix m m K} (hX : Xᵀ = -X) (h0 : X ≠ 0) :
    (X * X).trace < 0 := by
  have h := trace_mul_transpose_pos h0
  rwa [hX, Matrix.mul_neg, trace_neg, neg_pos] at h

section Functional

variable {m n D S F : Type*} [Fintype m] [Fintype n] [NonUnitalNonAssocSemiring D] [Star D]
  [AddCommMonoid S] [FunLike F D S] [AddMonoidHomClass F D S]

/-- An additive functional `τ` on `D` with `τ (a * star a) > 0` for every nonzero `a` is positive
on `trace (x * xᴴ)` for every nonzero matrix `x`. -/
theorem map_trace_mul_conjTranspose_self_pos [PartialOrder S] [IsOrderedAddMonoid S]
    (τ : F) (hτ : ∀ a : D, a ≠ 0 → 0 < τ (a * star a)) {x : Matrix m n D} (hx : x ≠ 0) :
    0 < τ (trace (x * xᴴ)) := by
  have hnonneg (a : D) : 0 ≤ τ (a * star a) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (hτ a ha).le
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    exact hx (ext h)
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, map_sum]
  exact (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnonneg _).2
    ⟨i, Finset.mem_univ _,
      (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ hnonneg _).2 ⟨j, Finset.mem_univ _, hτ _ hij⟩⟩

/-- For a cyclic additive functional `τ` on `D`, the value of `τ ∘ trace` at `g * x * xᴴ` is the
sum over the columns `v` of `x` of the Hermitian form `τ (vᴴ g v)`. -/
theorem map_trace_mul_mul_conjTranspose (τ : F) (hτ : ∀ a b : D, τ (a * b) = τ (b * a))
    (g : Matrix m m D) (x : Matrix m n D) :
    τ (trace (g * x * xᴴ)) = ∑ j, τ (star (fun i ↦ x i j) ⬝ᵥ (g *ᵥ fun i ↦ x i j)) := by
  simp only [trace, diag, map_sum]
  rw [sum_map_mul_comm τ hτ]
  simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum]

end Functional

end Matrix
