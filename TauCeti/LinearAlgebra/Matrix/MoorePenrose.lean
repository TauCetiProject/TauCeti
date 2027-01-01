/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Moore–Penrose inverses of matrices over star rings

A matrix `X` is a Moore–Penrose inverse of a matrix `A` when the four Penrose equations hold:
`A X A = A`, `X A X = X`, and both `A X` and `X A` are Hermitian. This predicate only needs a
possibly nonunital semiring with a star. Over a star-ordered field, MacDuffee's formula constructs
such an inverse from a full-rank factorization.

## Main definitions

* `Matrix.IsMoorePenroseInverse A X`: `X` satisfies the four Penrose equations for `A`.

## Main results

* `Matrix.isMoorePenroseInverse_iff`: characterization by the four Penrose equations.
* `Matrix.IsMoorePenroseInverse.unique`: a matrix has at most one Moore–Penrose inverse.
* `Matrix.IsMoorePenroseInverse.symm` and `Matrix.IsMoorePenroseInverse.conjTranspose`: the
  relation is symmetric and preserved by taking conjugate transposes.
* `Matrix.isMoorePenroseInverse_of_eq_mul`: MacDuffee's formula over a star-ordered field.

## References

* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Chapter 1, Section 6, Theorem 5.
-/

public section

namespace Matrix

/-- `X` is a Moore–Penrose inverse of `A`: the four Penrose equations `A X A = A`,
`X A X = X`, and `A X` and `X A` Hermitian hold. -/
structure IsMoorePenroseInverse {R m n : Type*} [Fintype m] [Fintype n] [NonUnitalSemiring R]
    [StarRing R]
    (A : Matrix m n R) (X : Matrix n m R) : Prop where
  /-- First Penrose equation: `X` is a generalized inverse of `A`. -/
  mul_mul_self : A * X * A = A
  /-- Second Penrose equation: `A` is a generalized inverse of `X`. -/
  mul_mul_self' : X * A * X = X
  /-- Third Penrose equation: `A X` is Hermitian. -/
  isHermitian_mul : (A * X).IsHermitian
  /-- Fourth Penrose equation: `X A` is Hermitian. -/
  isHermitian_mul' : (X * A).IsHermitian

/-- `X` is a Moore–Penrose inverse of `A` if and only if the four Penrose equations hold. -/
theorem isMoorePenroseInverse_iff {R m n : Type*} [Fintype m] [Fintype n] [NonUnitalSemiring R]
    [StarRing R] {A : Matrix m n R} {X : Matrix n m R} :
    IsMoorePenroseInverse A X ↔
      A * X * A = A ∧ X * A * X = X ∧ (A * X).IsHermitian ∧ (X * A).IsHermitian :=
  ⟨fun h ↦ ⟨h.mul_mul_self, h.mul_mul_self', h.isHermitian_mul, h.isHermitian_mul'⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **MacDuffee's formula.** Over a star-ordered field, if `A = F * G` with `F` of full column
rank and `G` of full row rank, then `Gᴴ * (G * Gᴴ)⁻¹ * (Fᴴ * F)⁻¹ * Fᴴ` is a Moore–Penrose
inverse of `A`. -/
theorem isMoorePenroseInverse_of_eq_mul {K m n k : Type*} [Field K] [StarRing K] [PartialOrder K]
    [StarOrderedRing K] [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n K} {F : Matrix m k K} {G : Matrix k n K} (hA : A = F * G)
    (hF : F.rank = Fintype.card k) (hG : G.rank = Fintype.card k) :
    IsMoorePenroseInverse A (Gᴴ * (G * Gᴴ)⁻¹ * (Fᴴ * F)⁻¹ * Fᴴ) := by
  subst hA
  have hP1 : G * Gᴴ * (G * Gᴴ)⁻¹ = 1 := mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_mul_conjTranspose_self_iff_rank_eq_card G).mpr hG))
  have hQ1 : (Fᴴ * F)⁻¹ * (Fᴴ * F) = 1 := nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_rank_eq_card F).mpr hF))
  have hPh := (isHermitian_mul_conjTranspose_self G).inv
  have hQh := (isHermitian_conjTranspose_mul_self F).inv
  generalize (G * Gᴴ)⁻¹ = P at hP1 hPh ⊢
  generalize (Fᴴ * F)⁻¹ = Q at hQ1 hQh ⊢
  have hAD : F * G * (Gᴴ * P * Q * Fᴴ) = F * Q * Fᴴ :=
    calc _ = F * (G * Gᴴ * P) * Q * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP1, Matrix.mul_one]
  have hDA : Gᴴ * P * Q * Fᴴ * (F * G) = Gᴴ * P * G :=
    calc _ = Gᴴ * P * (Q * (Fᴴ * F)) * G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ1, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAD]
    calc F * Q * Fᴴ * (F * G) = F * (Q * (Fᴴ * F)) * G := by simp only [Matrix.mul_assoc]
      _ = F * G := by rw [hQ1, Matrix.mul_one]
  · rw [hDA]
    calc Gᴴ * P * G * (Gᴴ * P * Q * Fᴴ) = Gᴴ * P * (G * Gᴴ * P) * Q * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Gᴴ * P * Q * Fᴴ := by rw [hP1, Matrix.mul_one]
  · rw [hAD]
    exact isHermitian_mul_mul_conjTranspose F hQh
  · rw [hDA]
    exact isHermitian_conjTranspose_mul_mul G hPh

variable {R m n : Type*} [Fintype m] [Fintype n] [NonUnitalSemiring R] [StarRing R]
  {A : Matrix m n R} {X Y : Matrix n m R}

/-- If `X` is a Moore–Penrose inverse of `A`, then `A` is a Moore–Penrose inverse of `X`. -/
protected theorem IsMoorePenroseInverse.symm (h : IsMoorePenroseInverse A X) :
    IsMoorePenroseInverse X A :=
  ⟨h.mul_mul_self', h.mul_mul_self, h.isHermitian_mul', h.isHermitian_mul⟩

/-- If `X` is a Moore–Penrose inverse of `A`, then `Xᴴ` is a Moore–Penrose inverse of `Aᴴ`. -/
protected theorem IsMoorePenroseInverse.conjTranspose (h : IsMoorePenroseInverse A X) :
    IsMoorePenroseInverse Aᴴ Xᴴ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc Aᴴ * Xᴴ * Aᴴ = (A * X * A)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ := by rw [h.mul_mul_self]
  · calc Xᴴ * Aᴴ * Xᴴ = (X * A * X)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Xᴴ := by rw [h.mul_mul_self']
  · rw [← conjTranspose_mul, h.isHermitian_mul'.eq]
    exact h.isHermitian_mul'
  · rw [← conjTranspose_mul, h.isHermitian_mul.eq]
    exact h.isHermitian_mul

/-- A matrix has at most one Moore–Penrose inverse: any two matrices satisfying the four Penrose
equations for `A` are equal. -/
theorem IsMoorePenroseInverse.unique (hX : IsMoorePenroseInverse A X)
    (hY : IsMoorePenroseInverse A Y) : X = Y := by
  have hleft : A * X = (A * Y) * (A * X) :=
    calc A * X = (A * Y * A) * X := by rw [hY.mul_mul_self]
      _ = (A * Y) * (A * X) := Matrix.mul_assoc _ _ _
  have hleft' : A * Y = (A * X) * (A * Y) :=
    calc A * Y = (A * X * A) * Y := by rw [hX.mul_mul_self]
      _ = (A * X) * (A * Y) := Matrix.mul_assoc _ _ _
  have hA : A * X = A * Y :=
    calc A * X = (A * X)ᴴ := hX.isHermitian_mul.eq.symm
      _ = ((A * Y) * (A * X))ᴴ := by rw [← hleft]
      _ = (A * X) * (A * Y) := by
        rw [conjTranspose_mul, hX.isHermitian_mul.eq, hY.isHermitian_mul.eq]
      _ = A * Y := hleft'.symm
  have hright : X * A = (X * A) * (Y * A) :=
    calc X * A = X * (A * Y * A) := by rw [hY.mul_mul_self]
      _ = (X * A) * (Y * A) := by simp only [Matrix.mul_assoc]
  have hright' : Y * A = (Y * A) * (X * A) :=
    calc Y * A = Y * (A * X * A) := by rw [hX.mul_mul_self]
      _ = (Y * A) * (X * A) := by simp only [Matrix.mul_assoc]
  have hB : X * A = Y * A :=
    calc X * A = (X * A)ᴴ := hX.isHermitian_mul'.eq.symm
      _ = ((X * A) * (Y * A))ᴴ := by rw [← hright]
      _ = (Y * A) * (X * A) := by
        rw [conjTranspose_mul, hX.isHermitian_mul'.eq, hY.isHermitian_mul'.eq]
      _ = Y * A := hright'.symm
  calc X = X * A * X := hX.mul_mul_self'.symm
    _ = X * (A * Y) := by rw [Matrix.mul_assoc, hA]
    _ = Y * A * Y := by rw [← Matrix.mul_assoc, hB]
    _ = Y := hY.mul_mul_self'

end Matrix
