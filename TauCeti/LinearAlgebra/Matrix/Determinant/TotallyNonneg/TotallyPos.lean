/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.IntervalCases

/-!
# Totally positive matrices

A matrix is *totally positive* if every minor with strictly increasing rows and columns has
positive determinant. This is the strict analogue of Mathlib's `Matrix.IsTotallyNonneg`. Totally
positive matrices satisfy the variation diminishing property in its strong form, comparing the
generous sign-change count of `A x` with the sparing count of `x`.

## Main definitions

* `Matrix.IsTotallyPos`: all finite minors with strictly increasing rows and columns have positive
  determinant.

## Main results

* `Matrix.IsTotallyPos.isTotallyNonneg`: a totally positive matrix is totally nonnegative.
* `Matrix.IsTotallyPos.submatrix`, `Matrix.IsTotallyPos.transpose`: total positivity passes to
  submatrices with strictly increasing rows and columns, and to the transpose.
* `Matrix.IsTotallyPos.diagonal_mul`, `Matrix.IsTotallyPos.mul_diagonal`: scaling the rows or the
  columns by positive factors preserves total positivity.
* `Matrix.IsTotallyPos.pos`, `Matrix.IsTotallyPos.det_pos`: the entries and, for a finite index
  type, the determinant of a totally positive matrix are positive.
* `Matrix.isTotallyPos_fin_two_iff`: a `2 × 2` matrix is totally positive if and only if its entries
  and its determinant are positive.

## References

* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  **22** (2000), 23–33.
* A. Pinkus, *Totally Positive Matrices*, Cambridge Tracts in Mathematics 181, Cambridge
  University Press, 2010.
-/

public section

namespace Matrix

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]
  {M : Matrix ι ι R} {f g : κ → ι}

/-- A matrix is totally positive if all its finite minors with strictly increasing rows and
columns have positive determinant. -/
def IsTotallyPos (M : Matrix ι ι R) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows cols : Fin n → ι⦄, StrictMono rows → StrictMono cols →
    0 < (M.submatrix rows cols).det

/-- `M` is totally positive exactly when each of its minors with strictly increasing rows and
columns has positive determinant. -/
theorem isTotallyPos_iff : M.IsTotallyPos ↔
    ∀ ⦃n : ℕ⦄ ⦃rows cols : Fin n → ι⦄, StrictMono rows → StrictMono cols →
      0 < (M.submatrix rows cols).det :=
  Iff.rfl

/-- A minor of a totally positive matrix on strictly increasing rows and columns is positive. -/
theorem IsTotallyPos.det_submatrix_pos (hM : M.IsTotallyPos) {n : ℕ} {rows cols : Fin n → ι}
    (hrows : StrictMono rows) (hcols : StrictMono cols) : 0 < (M.submatrix rows cols).det :=
  hM hrows hcols

/-- A totally positive matrix is totally nonnegative. -/
protected theorem IsTotallyPos.isTotallyNonneg (hM : M.IsTotallyPos) : M.IsTotallyNonneg :=
  fun _ _ _ hrows hcols ↦ (hM hrows hcols).le

/-- A submatrix of a totally positive matrix on strictly increasing rows and columns is totally
positive. -/
protected theorem IsTotallyPos.submatrix (hM : M.IsTotallyPos) (hf : StrictMono f)
    (hg : StrictMono g) : (M.submatrix f g).IsTotallyPos :=
  fun _ _ _ hrows hcols ↦ by simpa using hM (hf.comp hrows) (hg.comp hcols)

/-- The transpose of a totally positive matrix is totally positive. -/
protected theorem IsTotallyPos.transpose (hM : M.IsTotallyPos) : Mᵀ.IsTotallyPos :=
  fun _ _ _ hrows hcols ↦ by simpa [← transpose_submatrix] using hM hcols hrows

/-- A matrix is totally positive exactly when its transpose is. -/
@[simp]
theorem isTotallyPos_transpose_iff : Mᵀ.IsTotallyPos ↔ M.IsTotallyPos :=
  ⟨(·.transpose), (·.transpose)⟩

/-- Every entry of a totally positive matrix is positive. -/
theorem IsTotallyPos.pos (hM : M.IsTotallyPos) (i j : ι) : 0 < M i j := by
  have hrows : StrictMono ![i] := Subsingleton.strictMono _
  have hcols : StrictMono ![j] := Subsingleton.strictMono _
  have h := hM hrows hcols
  rw [det_fin_one] at h
  simpa using h

/-- Scaling the rows of a totally positive matrix by positive factors gives a totally positive
matrix. -/
protected theorem IsTotallyPos.diagonal_mul [IsStrictOrderedRing R] [Fintype ι] [DecidableEq ι]
    (hM : M.IsTotallyPos) {d : ι → R} (hd : ∀ i, 0 < d i) : (diagonal d * M).IsTotallyPos := by
  intro n rows cols hrows hcols
  have h : (diagonal d * M).submatrix rows cols =
      diagonal (d ∘ rows) * M.submatrix rows cols := by
    ext i j
    simp
  rw [h, det_mul, det_diagonal]
  exact mul_pos (Finset.prod_pos fun i _ ↦ hd _) (hM hrows hcols)

/-- Scaling the columns of a totally positive matrix by positive factors gives a totally positive
matrix. -/
protected theorem IsTotallyPos.mul_diagonal [IsStrictOrderedRing R] [Fintype ι] [DecidableEq ι]
    (hM : M.IsTotallyPos) {d : ι → R} (hd : ∀ i, 0 < d i) : (M * diagonal d).IsTotallyPos := by
  simpa [transpose_mul] using (hM.transpose.diagonal_mul hd).transpose

/-- The determinant of a finite square totally positive matrix is positive. -/
theorem IsTotallyPos.det_pos {ι : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : M.IsTotallyPos) : 0 < M.det := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  rw [← det_submatrix_equiv_self e.toEquiv M]
  exact hM e.strictMono e.strictMono

/-- A `2 × 2` matrix is totally positive if and only if its entries and its determinant are
positive. -/
theorem isTotallyPos_fin_two_iff [ZeroLEOneClass R] {A : Matrix (Fin 2) (Fin 2) R} :
    A.IsTotallyPos ↔ (∀ i j, 0 < A i j) ∧ 0 < A.det := by
  refine ⟨fun h ↦ ⟨h.pos, h.det_pos⟩, fun ⟨hpos, hdet⟩ ↦ isTotallyPos_iff.2 ?_⟩
  have : Nontrivial R := ⟨_, _, (hpos 0 0).ne⟩
  intro k rows cols hrows hcols
  have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simp
  · simpa using hpos _ _
  · rw [hrows.eq_id, hcols.eq_id, submatrix_id_id]
    exact hdet

end Matrix
