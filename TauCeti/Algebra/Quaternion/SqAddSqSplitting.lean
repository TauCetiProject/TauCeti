/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.FieldTheory.Finite.Basic

/-!
# Matrix representations of the Hamilton quaternions

Let `R` be a commutative ring and let `x, y ∈ R` satisfy `x² + y² + 1 = 0`. Then

```text
i ↦ !![x, -y; -y, -x],   j ↦ !![0, 1; -1, 0]
```

extends to an `R`-algebra homomorphism `ℍ[R] →ₐ[R] M₂(R)`. It takes the norm to the determinant and
quaternion conjugation to the adjugate. Such `x` and `y` exist in every domain of positive
characteristic, in particular in every finite field.

## Main definitions

* `Quaternion.sqAddSqToMatrix`: the representation `ℍ[R] →ₐ[R] M₂(R)` attached to a solution of
  `x² + y² + 1 = 0`.

## Main results

* `Quaternion.sqAddSqToMatrix_apply`: its entries.
* `Quaternion.det_sqAddSqToMatrix`: the determinant is the norm.
* `Quaternion.sqAddSqToMatrix_star`: conjugation becomes the adjugate.
* `CharP.exists_sq_add_sq_add_one_eq_zero`: a domain of positive characteristic has a solution of
  `x² + y² + 1 = 0`.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  Propositions 2.5.2 and 2.5.3, p. 58.
-/

public section

open scoped Quaternion

namespace Quaternion

variable {R : Type*} [CommRing R] {x y : R}

/-- The images of `i`, `j` and `k` under the representation attached to `x² + y² + 1 = 0`. -/
private def sqAddSqBasis (h : x ^ 2 + y ^ 2 + 1 = 0) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) R) (-1 : R) 0 (-1) where
  i := !![x, -y; -y, -x]
  j := !![0, 1; -1, 0]
  k := !![y, x; x, -y]
  i_mul_i := by
    have h' : x * x + y * y = -1 := by linear_combination h
    simp [Matrix.one_fin_two, h', add_comm (y * y), mul_comm]
  j_mul_j := by simp [Matrix.one_fin_two]
  i_mul_j := by simp
  j_mul_i := by simp

/-- For `x² + y² + 1 = 0` in a commutative ring `R`, the `R`-algebra homomorphism
`ℍ[R] →ₐ[R] M₂(R)` with `i ↦ !![x, -y; -y, -x]` and `j ↦ !![0, 1; -1, 0]`. -/
def sqAddSqToMatrix (h : x ^ 2 + y ^ 2 + 1 = 0) : ℍ[R] →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (sqAddSqBasis h).liftHom

/-- The entries of the representation attached to `x² + y² + 1 = 0`. -/
theorem sqAddSqToMatrix_apply (h : x ^ 2 + y ^ 2 + 1 = 0) (a : ℍ[R]) :
    sqAddSqToMatrix h a =
      !![a.re + a.imI * x + a.imK * y, -(a.imI * y) + a.imJ + a.imK * x;
        -(a.imI * y) - a.imJ + a.imK * x, a.re - a.imI * x - a.imK * y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqAddSqToMatrix, sqAddSqBasis, QuaternionAlgebra.Basis.lift,
      Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]

/-- The representation attached to `x² + y² + 1 = 0` takes the norm to the determinant. -/
@[simp]
theorem det_sqAddSqToMatrix (h : x ^ 2 + y ^ 2 + 1 = 0) (a : ℍ[R]) :
    (sqAddSqToMatrix h a).det = normSq a := by
  rw [sqAddSqToMatrix_apply, Matrix.det_fin_two_of, normSq_def']
  linear_combination -(a.imI ^ 2 + a.imK ^ 2) * h

/-- The representation attached to `x² + y² + 1 = 0` takes conjugation to the adjugate. -/
@[simp]
theorem sqAddSqToMatrix_star (h : x ^ 2 + y ^ 2 + 1 = 0) (a : ℍ[R]) :
    sqAddSqToMatrix h (star a) = (sqAddSqToMatrix h a).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sqAddSqToMatrix_apply] <;> ring

end Quaternion

/-- A domain of positive characteristic, in particular every finite field, has a solution of
`x² + y² + 1 = 0`. -/
theorem CharP.exists_sq_add_sq_add_one_eq_zero (R : Type*) [Ring R] [IsDomain R] (p : ℕ)
    [NeZero p] [CharP R p] : ∃ x y : R, x ^ 2 + y ^ 2 + 1 = 0 := by
  obtain ⟨a, b, h⟩ := CharP.sq_add_sq R p (-1)
  exact ⟨a, b, by simp [h]⟩
