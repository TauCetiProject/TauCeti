/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Data.Matrix.Block

/-!
# Albert's criterion and the shorted matrix

Let `M = [[A, B], [Bᴴ, D]]` be a block matrix and `U` any matrix with `A U = B`. When `A` is
Hermitian, the congruence by `[[1, U], [0, 1]]` carries the block-diagonal matrix
`[[A, 0], [0, D - Bᴴ U]]` to `M`. Hence `M` is positive semidefinite exactly when `A` and
`D - Bᴴ U` are; no block need be invertible.

A positive-semidefinite `M` always admits such a `U`: the kernel of `A` lies in the kernel of
`Bᴴ`, so for every generalized inverse `G` of `A`, that is every `G` with `A G A = A`, the
identity `A G B = B` holds and `U = G B` works. This gives **Albert's criterion**: `M` is positive
semidefinite exactly when `A` is, `A G B = B`, and the generalized Schur complement
`D - Bᴴ G B` is positive semidefinite. For a positive-definite `A` and `G = A⁻¹` this recovers
Mathlib's `Matrix.PosSemidef.fromBlocks₁₁`. The criterion holds over every commutative
star-ordered ring with a proper star, in particular over `ℝ` and `ℂ`.

Over `ℝ` or `ℂ`, with the Loewner order, the matrices `X` for which `M - [[0, 0], [0, X]]` is
positive semidefinite are exactly those below `D - Bᴴ U`. So the generalized Schur complement
`D - Bᴴ G B` of a positive-semidefinite `M` is the greatest of them: the **shorted matrix** of
`M` (Krein; Anderson and Trapp).

## Main results

* `Matrix.posSemidef_fromBlocks_iff_of_mul_eq`: if `A * U = B`, then `[[A, B], [Bᴴ, D]]` is
  positive semidefinite exactly when `A` and `D - Bᴴ * U` are.
* `Matrix.PosSemidef.mul_mul_eq_of_fromBlocks`: in a positive-semidefinite `[[A, B], [Bᴴ, D]]`,
  every generalized inverse `G` of `A` satisfies `A * G * B = B`.
* `Matrix.posSemidef_fromBlocks_iff`: **Albert's criterion** with a generalized inverse.
* `Matrix.setOf_posSemidef_fromBlocks_sub_eq_Iic`: the matrices `X` with
  `[[A, B], [Bᴴ, D]] - [[0, 0], [0, X]]` positive semidefinite form the Loewner interval below
  `D - Bᴴ * U`.
* `Matrix.PosSemidef.isGreatest_shorted`: the generalized Schur complement is the shorted matrix.

## References

* A. Albert, *Conditions for positive and nonnegative definiteness in terms of
  pseudoinverses*, SIAM J. Appl. Math. 17 (1969), 434–440.
* W. N. Anderson, Jr. and G. E. Trapp, *Shorted operators. II*, SIAM J. Appl. Math. 28 (1975),
  60–71.
* J. Friedrich, M. Günther, L. Klotz, *A generalized Schur complement for non-negative
  operators on linear spaces*, arXiv:1708.01545 (2017), Theorem 6.1 and Corollary 6.3.
* J. Gallier, *The Schur complement and symmetric positive semidefinite (and definite)
  matrices*, notes, University of Pennsylvania (2019), Theorem 4.3.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {m n : Type*} [Fintype m]

section Ring

variable {R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- `Matrix.posSemidef_fromBlocks_iff_of_mul_eq` for a finite trailing index type. -/
private theorem posSemidef_fromBlocks_iff_of_mul_eq_aux [Finite n] {A : Matrix m m R}
    {B : Matrix m n R} {D : Matrix n n R} {U : Matrix m n R} (hU : A * U = B) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ A.PosSemidef ∧ (D - Bᴴ * U).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  -- The block matrix is the congruence of `[[A, 0], [0, D - Bᴴ U]]` by `P = [[1, U], [0, 1]]`,
  -- which is invertible with inverse `[[1, -U], [0, 1]]`.
  have hP : IsUnit (fromBlocks 1 U 0 1 : Matrix (m ⊕ n) (m ⊕ n) R) :=
    (Units.mk (fromBlocks 1 U 0 1) (fromBlocks 1 (-U) 0 1) (by simp [fromBlocks_multiply])
      (by simp [fromBlocks_multiply])).isUnit
  have hcongr (hA : Aᴴ = A) : fromBlocks A B Bᴴ D =
      star (fromBlocks 1 U 0 1 : Matrix (m ⊕ n) (m ⊕ n) R) * fromBlocks A 0 0 (D - Bᴴ * U) *
        fromBlocks 1 U 0 1 := by
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_one]
    exact fromBlocks_eq_mul_fromBlocks_zero_mul A D hU (by rw [← hU, conjTranspose_mul, hA])
  constructor
  · intro h
    have hA : A.PosSemidef := by simpa using h.toBlocks₁₁
    rwa [hcongr hA.isHermitian.eq, IsUnit.posSemidef_star_left_conjugate_iff hP,
      posSemidef_fromBlocks_zero₁₂_zero₂₁_iff] at h
  · rintro ⟨hA, hS⟩
    rw [hcongr hA.isHermitian.eq, IsUnit.posSemidef_star_left_conjugate_iff hP,
      posSemidef_fromBlocks_zero₁₂_zero₂₁_iff]
    exact ⟨hA, hS⟩

/-- **Positive semidefiniteness through a generalized Schur complement.** If `A * U = B`, then
the block matrix `[[A, B], [Bᴴ, D]]` is positive semidefinite exactly when `A` and
`D - Bᴴ * U` are. No block need be invertible, and the trailing index type may be infinite. -/
theorem posSemidef_fromBlocks_iff_of_mul_eq {A : Matrix m m R} {B : Matrix m n R}
    {D : Matrix n n R} {U : Matrix m n R} (hU : A * U = B) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ A.PosSemidef ∧ (D - Bᴴ * U).PosSemidef := by
  classical
  -- Both sides are tested on finite principal submatrices: those of the block matrix on
  -- `m ⊕ s`, and those of `D - Bᴴ * U` on `s`, for the finite subsets `s` of `n`. This
  -- reduction follows Mathlib's proof of `Matrix.PosSemidef.fromBlocks₁₁`.
  rw [posSemidef_iff_submatrix_of_forall_finset (fun s : Finset n ↦ Sum.map id ((↑) : s → n))
      fun t ↦ ⟨t.toRight, by rintro (_ | _) h <;> simp_all⟩,
    posSemidef_iff_submatrix_finset (M := D - Bᴴ * U), ← forall_and_left]
  refine forall_congr' fun s ↦ ?_
  simp only [fromBlocks_submatrix_sumMap, submatrix_id_id, submatrix_sub, Pi.sub_apply,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  refine posSemidef_fromBlocks_iff_of_mul_eq_aux ?_
  simpa [submatrix_mul _ _ _ id _ Function.bijective_id] using
    congrArg (submatrix · id ((↑) : s → n)) hU

end Ring

section StarOrderedRing

variable {R : Type*} [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [IsProperStar R]

/-- In a positive-semidefinite block matrix `[[A, B], [Bᴴ, D]]`, every generalized inverse `G`
of `A`, that is every `G` with `A * G * A = A`, satisfies `A * G * B = B`: the range of `B` lies
in the range of `A`. -/
theorem PosSemidef.mul_mul_eq_of_fromBlocks {A G : Matrix m m R} {B : Matrix m n R}
    {D : Matrix n n R} (h : (fromBlocks A B Bᴴ D).PosSemidef) (hG : A * G * A = A) :
    A * G * B = B := by
  classical
  have hA : Aᴴ = A := by simpa using h.toBlocks₁₁.isHermitian.eq
  -- `Gᴴ` is a generalized inverse of `A` too, so every column of `1 - Gᴴ * A` is a null vector
  -- of `A`, hence of `Bᴴ`.
  have hG' : A * (1 - Gᴴ * A) = 0 := by
    have := congrArg (·ᴴ) hG
    rw [conjTranspose_mul, conjTranspose_mul, hA, ← Matrix.mul_assoc] at this
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, this, sub_self]
  have hB : Bᴴ * (1 - Gᴴ * A) = 0 := by
    refine ext_iff_mulVec.2 fun v ↦ ?_
    rw [zero_mulVec, ← mulVec_mulVec]
    simpa using h.toBlocks₂₁_mulVec_eq_zero (x := (1 - Gᴴ * A) *ᵥ v)
      (by rw [toBlocks_fromBlocks₁₁, mulVec_mulVec, hG', zero_mulVec])
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at hB
  simpa [conjTranspose_mul, hA, Matrix.mul_assoc] using (congrArg (·ᴴ) hB).symm

/-- **Albert's criterion.** For any generalized inverse `G` of `A`, that is any `G` with
`A * G * A = A`, the block matrix `[[A, B], [Bᴴ, D]]` is positive semidefinite exactly when `A` is,
`A * G * B = B`, and the generalized Schur complement `D - Bᴴ * G * B` is positive
semidefinite. -/
theorem posSemidef_fromBlocks_iff {A G : Matrix m m R} {B : Matrix m n R} {D : Matrix n n R}
    (hG : A * G * A = A) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔
      A.PosSemidef ∧ A * G * B = B ∧ (D - Bᴴ * G * B).PosSemidef := by
  have key (hGB : A * G * B = B) :
      (fromBlocks A B Bᴴ D).PosSemidef ↔ A.PosSemidef ∧ (D - Bᴴ * G * B).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_of_mul_eq (U := G * B) (by rw [← Matrix.mul_assoc, hGB]),
      ← Matrix.mul_assoc]
  refine ⟨fun h ↦ ?_, fun ⟨hA, hGB, hS⟩ ↦ (key hGB).2 ⟨hA, hS⟩⟩
  have hGB := h.mul_mul_eq_of_fromBlocks hG
  obtain ⟨hA, hS⟩ := (key hGB).1 h
  exact ⟨hA, hGB, hS⟩

end StarOrderedRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `A` is positive semidefinite and `A * U = B`, then the matrices `X` for which
`[[A, B], [Bᴴ, D]] - [[0, 0], [0, X]]` is positive semidefinite are, in the Loewner order,
exactly those below `D - Bᴴ * U`. -/
theorem setOf_posSemidef_fromBlocks_sub_eq_Iic {A : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    {D : Matrix n n 𝕜} {U : Matrix m n 𝕜} (hA : A.PosSemidef) (hU : A * U = B) :
    {X : Matrix n n 𝕜 | (fromBlocks A B Bᴴ D - fromBlocks 0 0 0 X).PosSemidef} =
      Set.Iic (D - Bᴴ * U) := by
  ext X
  have hsub : fromBlocks A B Bᴴ D - fromBlocks 0 0 0 X = fromBlocks A B Bᴴ (D - X) := by
    simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  rw [Set.mem_ofPred_eq, hsub, posSemidef_fromBlocks_iff_of_mul_eq hU, Set.mem_Iic, le_iff,
    sub_right_comm]
  exact and_iff_right hA

/-- **The shorted matrix.** If `M = [[A, B], [Bᴴ, D]]` is positive semidefinite and
`A * G * A = A`, then the generalized Schur complement `D - Bᴴ * G * B` is, in the Loewner order,
the greatest `X` for which `M - [[0, 0], [0, X]]` is positive semidefinite. -/
theorem PosSemidef.isGreatest_shorted {A G : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    {D : Matrix n n 𝕜} (h : (fromBlocks A B Bᴴ D).PosSemidef) (hG : A * G * A = A) :
    IsGreatest {X : Matrix n n 𝕜 | (fromBlocks A B Bᴴ D - fromBlocks 0 0 0 X).PosSemidef}
      (D - Bᴴ * G * B) := by
  have hGB : A * (G * B) = B := by rw [← Matrix.mul_assoc, h.mul_mul_eq_of_fromBlocks hG]
  rw [setOf_posSemidef_fromBlocks_sub_eq_Iic (by simpa using h.toBlocks₁₁) hGB,
    Matrix.mul_assoc]
  exact isGreatest_Iic

end RCLike

end Matrix
