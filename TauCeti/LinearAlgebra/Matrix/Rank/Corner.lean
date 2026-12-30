/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

/-!
# The ranks of the lower left corners of a square matrix

A lower left corner of an `n × n` matrix is the submatrix formed by the rows from some index on and
the columns before some index. This file defines the ranks of these corners. They do not increase
under multiplication by upper triangular matrices, on either side, and the reflection in the
antidiagonal permutes them.

## Main definitions

* `Matrix.cornerRank A i j`: the rank of the submatrix of `A` formed by the rows `a ≥ i` and the
  columns `b < j`.

## Main results

* `Matrix.cornerRank_mul_mul_le`: multiplication by upper triangular matrices does not increase the
  corner ranks.
* `Matrix.cornerRank_antitranspose`: the corner ranks of the antitranspose.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The rank of the lower left corner of `A` formed by the rows `a ≥ i` and the columns `b < j`. The
bounds `i` and `j` range over `Fin (n + 1)`, so that a corner may be empty or all of `A`. The corner
is filled up by zeros to a square matrix; see `Matrix.cornerRank_def`. -/
noncomputable def cornerRank (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n + 1)) : ℕ :=
  (diagonal (fun a : Fin n ↦ if i ≤ a.castSucc then (1 : R) else 0) * A *
    diagonal (fun b : Fin n ↦ if b.castSucc < j then (1 : R) else 0)).rank

/-- The corner rank of `A` is the rank of `A` with all entries outside the corner replaced by
zero. -/
theorem cornerRank_def (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n + 1)) :
    A.cornerRank i j =
      (of fun a b : Fin n ↦ if i ≤ a.castSucc ∧ b.castSucc < j then A a b else 0).rank := by
  rw [cornerRank]
  congr 1
  ext a b
  by_cases h₁ : i ≤ a.castSucc <;> by_cases h₂ : b.castSucc < j <;> simp [h₁, h₂]

/-- The corner ranks of an `n × n` matrix are at most `n`. -/
theorem cornerRank_le [Nontrivial R] (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n + 1)) :
    A.cornerRank i j ≤ n :=
  (rank_le_card_width _).trans_eq (Fintype.card_fin n)

/-- Multiplication by upper triangular matrices does not increase the corner ranks. -/
theorem cornerRank_mul_mul_le {A B C : Matrix (Fin n) (Fin n) R}
    (hB : B.IsUpperTriangular) (hC : C.IsUpperTriangular) (i j : Fin (n + 1)) :
    (B * A * C).cornerRank i j ≤ A.cornerRank i j := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (B * A * C) A]
  let P : Matrix (Fin n) (Fin n) R := diagonal fun a ↦ if i ≤ a.castSucc then 1 else 0
  let Q : Matrix (Fin n) (Fin n) R := diagonal fun b ↦ if b.castSucc < j then 1 else 0
  have hP : P * B = P * B * P := by
    ext a b
    simp only [P, diagonal_mul, mul_diagonal]
    by_cases hb : i ≤ b.castSucc
    · simp [hb]
    · by_cases ha : i ≤ a.castSucc
      · simp [hB (show b < a from Fin.castSucc_lt_castSucc_iff.1 ((not_le.1 hb).trans_le ha))]
      · simp [ha]
  have hQ : C * Q = Q * C * Q := by
    ext a b
    simp only [Q, diagonal_mul, mul_diagonal]
    by_cases ha : a.castSucc < j
    · simp [ha]
    · by_cases hb : b.castSucc < j
      · simp [hC (show b < a from Fin.castSucc_lt_castSucc_iff.1 (hb.trans_le (not_lt.1 ha)))]
      · simp [hb]
  have h : P * (B * A * C) * Q = P * B * (P * A * Q) * (C * Q) := calc
    _ = P * B * A * (C * Q) := by simp only [Matrix.mul_assoc]
    _ = P * B * P * A * (Q * C * Q) := by rw [← hP, ← hQ]
    _ = _ := by simp only [Matrix.mul_assoc]
  exact (congrArg rank h).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- The reflection in the antidiagonal maps lower left corners to lower left corners, and the corner
ranks change accordingly. -/
theorem cornerRank_antitranspose {k : Type*} [Field k] (A : Matrix (Fin n) (Fin n) k)
    (i j : Fin (n + 1)) : A.antitranspose.cornerRank i j = A.cornerRank j.rev i.rev := by
  rw [cornerRank_def, cornerRank_def, ← rank_transpose, ← rank_submatrix _ Fin.revPerm Fin.revPerm]
  congr 1
  ext a b
  have h₁ : i ≤ b.rev.castSucc ↔ b.castSucc < i.rev := by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_rev]; omega
  have h₂ : a.rev.castSucc < j ↔ j.rev ≤ a.castSucc := by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_rev]; omega
  simp only [transpose_apply, submatrix_apply, of_apply, Fin.revPerm_apply, antitranspose_apply,
    Fin.rev_rev, h₁, h₂, and_comm]

end Matrix
