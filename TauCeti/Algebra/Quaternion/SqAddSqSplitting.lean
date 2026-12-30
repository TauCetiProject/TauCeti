/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Algebra.CharP.SumSquares
public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.Algebra.Quaternion.NormForm

/-!
# Matrix representations of the Hamilton quaternions

Let `R` be a commutative ring and let `x, y ∈ R` satisfy `x² + y² + 1 = 0`. Then

```text
i ↦ !![x, -y; -y, -x],   j ↦ !![0, 1; -1, 0]
```

extends to an `R`-algebra homomorphism `ℍ[R] →ₐ[R] M₂(R)`. It takes the norm to the determinant and
quaternion conjugation to the adjugate. Such `x` and `y` exist in every ring of prime
characteristic, in particular in every finite field.

## Main definitions

* `QuaternionAlgebra.normEqToMatrix`: the general representation of `ℍ[R,a,b]` attached to
  `a = x² - b y²`. Its entry, determinant and adjugate formulas specialize as follows.
* `Quaternion.sqAddSqToMatrix`: the representation `ℍ[R] →ₐ[R] M₂(R)` attached to a solution of
  `x² + y² + 1 = 0`.

## Main results

* `Quaternion.sqAddSqToMatrix_apply`: its entries.
* `Quaternion.det_sqAddSqToMatrix`: the determinant is the norm.
* `Quaternion.sqAddSqToMatrix_star`: conjugation becomes the adjugate.
* `TauCeti.quaternionSplitting_mul`, `TauCeti.det_quaternionSplitting`: under the conic equation,
  the matrix map on integral quaternions is multiplicative and its determinant is the norm.

The definition of `TauCeti.quaternionSplitting` is adapted from
`ASGT/ExpanderGraphs/Constructions.lean` of B. Braams,
`lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>).

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  Propositions 2.5.2 and 2.5.3, p. 58.
-/

public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] {a b x y : R}

/-- Images of the quaternion generators from a solution of the norm equation. -/
private def normEqMatrixBasis (h : a = x ^ 2 - b * y ^ 2) :
    Basis (Matrix (Fin 2) (Fin 2) R) a 0 b where
  i := !![x, -y; b * y, -x]
  j := !![0, 1; b, 0]
  k := !![-(b * y), x; -(b * x), b * y]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h] <;> ring
  j_mul_j := by simp [Matrix.one_fin_two]
  i_mul_j := by simp [mul_comm]
  j_mul_i := by simp

/-- The matrix representation of `ℍ[R,a,b]` attached to a solution of `a = x² - b y²`. -/
def normEqToMatrix (h : a = x ^ 2 - b * y ^ 2) : ℍ[R,a,b] →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (normEqMatrixBasis h).liftHom

/-- Entries of the representation attached to the norm equation. -/
theorem normEqToMatrix_apply (h : a = x ^ 2 - b * y ^ 2) (q : ℍ[R,a,b]) :
    normEqToMatrix h q =
      !![q.re + q.imI * x - q.imK * (b * y), -(q.imI * y) + q.imJ + q.imK * x;
        q.imI * (b * y) + q.imJ * b - q.imK * (b * x), q.re - q.imI * x + q.imK * (b * y)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normEqToMatrix, normEqMatrixBasis, Basis.lift, Algebra.algebraMap_eq_smul_one,
      sub_eq_add_neg]

/-- The determinant of the representation is the quaternion norm form. -/
@[simp]
theorem det_normEqToMatrix (h : a = x ^ 2 - b * y ^ 2) (q : ℍ[R,a,b]) :
    (normEqToMatrix h q).det = normForm a 0 b q := by
  rw [normEqToMatrix_apply, Matrix.det_fin_two_of, normForm_apply_coordinates]
  linear_combination (q.imI ^ 2 - b * q.imK ^ 2) * h

/-- Quaternion conjugation acts by the adjugate in the representation. -/
@[simp]
theorem normEqToMatrix_star (h : a = x ^ 2 - b * y ^ 2) (q : ℍ[R,a,b]) :
    normEqToMatrix h (star q) = (normEqToMatrix h q).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normEqToMatrix_apply] <;> ring

end QuaternionAlgebra

namespace Quaternion

variable {R : Type*} [CommRing R] {x y : R}

/-- For `x² + y² + 1 = 0` in a commutative ring `R`, the `R`-algebra homomorphism
`ℍ[R] →ₐ[R] M₂(R)` with `i ↦ !![x, -y; -y, -x]` and `j ↦ !![0, 1; -1, 0]`. -/
def sqAddSqToMatrix (h : x ^ 2 + y ^ 2 + 1 = 0) : ℍ[R] →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  QuaternionAlgebra.normEqToMatrix (x := x) (y := y) (by linear_combination -h)

/-- The entries of the representation attached to `x² + y² + 1 = 0`. -/
theorem sqAddSqToMatrix_apply (h : x ^ 2 + y ^ 2 + 1 = 0) (a : ℍ[R]) :
    sqAddSqToMatrix h a =
      !![a.re + a.imI * x + a.imK * y, -(a.imI * y) + a.imJ + a.imK * x;
        -(a.imI * y) - a.imJ + a.imK * x, a.re - a.imI * x - a.imK * y] := by
  simp [sqAddSqToMatrix, QuaternionAlgebra.normEqToMatrix_apply, sub_eq_add_neg]

/-- The representation attached to `x² + y² + 1 = 0` takes the norm to the determinant. -/
@[simp]
theorem det_sqAddSqToMatrix (h : x ^ 2 + y ^ 2 + 1 = 0) (a : ℍ[R]) :
    (sqAddSqToMatrix h a).det = normSq a := by
  rw [sqAddSqToMatrix, QuaternionAlgebra.det_normEqToMatrix, normSq_eq_normForm]

/-- The representation attached to `x² + y² + 1 = 0` takes conjugation to the adjugate. -/
@[simp]
theorem sqAddSqToMatrix_star (h : x ^ 2 + y ^ 2 + 1 = 0) (a : ℍ[R]) :
    sqAddSqToMatrix h (star a) = (sqAddSqToMatrix h a).adjugate := by
  rw [sqAddSqToMatrix, QuaternionAlgebra.normEqToMatrix_star]

end Quaternion

open Matrix

namespace TauCeti

/-! ### Matrices of integral quaternions -/

section Splitting

variable {R : Type*} [CommRing R] {x y : R}

/-- The matrix over a commutative ring `R` attached to `x, y ∈ R` and an integral quaternion. If
`x² + y² + 1 = 0`, it is the image of the reduction of the quaternion under the representation
`ℍ[R] →ₐ[R] M₂(R)` of `Quaternion.sqAddSqToMatrix`; see
`TauCeti.quaternionSplitting_eq_sqAddSqToMatrix`. -/
def quaternionSplitting (x y : R) (α : ℍ[ℤ]) : Matrix (Fin 2) (Fin 2) R :=
  !![α.re + α.imI * x + α.imK * y, -(α.imI * y) + α.imJ + α.imK * x;
    -(α.imI * y) - α.imJ + α.imK * x, α.re - α.imI * x - α.imK * y]

/-- The entries of `quaternionSplitting x y α`. -/
theorem quaternionSplitting_def (x y : R) (α : ℍ[ℤ]) :
    quaternionSplitting x y α =
      !![α.re + α.imI * x + α.imK * y, -(α.imI * y) + α.imJ + α.imK * x;
        -(α.imI * y) - α.imJ + α.imK * x, α.re - α.imI * x - α.imK * y] :=
  (rfl)

/-- For `x² + y² + 1 = 0`, the matrix map is reduction to `ℍ[R]` followed by the representation
`Quaternion.sqAddSqToMatrix`. -/
theorem quaternionSplitting_eq_sqAddSqToMatrix (h : x ^ 2 + y ^ 2 + 1 = 0) (α : ℍ[ℤ]) :
    quaternionSplitting x y α =
      Quaternion.sqAddSqToMatrix h (Quaternion.map (Int.castRingHom R) α) := by
  simp [quaternionSplitting_def, Quaternion.sqAddSqToMatrix_apply]

/-- The matrix map takes `1` to `1`. -/
@[simp]
theorem quaternionSplitting_one (x y : R) : quaternionSplitting x y 1 = 1 := by
  simp [quaternionSplitting_def, one_fin_two]

/-- The matrix map commutes with negation. -/
@[simp]
theorem quaternionSplitting_neg (x y : R) (α : ℍ[ℤ]) :
    quaternionSplitting x y (-α) = -quaternionSplitting x y α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionSplitting_def] <;> ring

/-- The matrix map takes conjugation to the adjugate. -/
@[simp]
theorem quaternionSplitting_star (x y : R) (α : ℍ[ℤ]) :
    quaternionSplitting x y (star α) = (quaternionSplitting x y α).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionSplitting_def] <;> ring

/-- For `x² + y² + 1 = 0` the matrix map is multiplicative. -/
theorem quaternionSplitting_mul (h : x ^ 2 + y ^ 2 + 1 = 0) (α β : ℍ[ℤ]) :
    quaternionSplitting x y (α * β) = quaternionSplitting x y α * quaternionSplitting x y β := by
  simp only [quaternionSplitting_eq_sqAddSqToMatrix h, map_mul]

/-- For `x² + y² + 1 = 0` the determinant of the matrix map is the norm. -/
theorem det_quaternionSplitting (h : x ^ 2 + y ^ 2 + 1 = 0) (α : ℍ[ℤ]) :
    (quaternionSplitting x y α).det = (Quaternion.normSq α : ℤ) := by
  rw [quaternionSplitting_eq_sqAddSqToMatrix h, Quaternion.det_sqAddSqToMatrix]
  simp [Quaternion.normSq_def']

end Splitting

end TauCeti
