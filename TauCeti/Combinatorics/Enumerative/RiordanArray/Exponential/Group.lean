/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.RiordanArray.Exponential.Basic
public import TauCeti.Combinatorics.Enumerative.RiordanArray.Group
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.LinearAlgebra.Matrix.Triangular.Truncation

/-!
# The exponential representation of the Riordan group

Let `A` be a commutative `ℚ`-algebra. Besides its matrix `(d, h)` with entries `[tⁿ] d hᵏ`, an
element `(d, h)` of the Riordan group has an *exponential matrix*, the exponential Riordan array
`[d, h]` with entries `n!/k! [tⁿ] d hᵏ`. The two are conjugate by the diagonal matrix of the
factorials, so the exponential matrices also represent the Riordan group faithfully by lower
triangular matrices. In umbral calculus the rows of `[d, h]` are the coefficients of a Sheffer
sequence, and this product of matrices is umbral composition.

## Main definitions

* `TauCeti.RiordanGroup.toExpMatrix`: the exponential matrix `[d, h]` of an element `(d, h)`.

## Main results

* `TauCeti.RiordanGroup.factorial_mul_toExpMatrix`: conjugation by factorials,
  `k! [d, h]_{n,k} = n! (d, h)_{n,k}`.
* `TauCeti.RiordanGroup.toExpMatrix_mul`, `TauCeti.RiordanGroup.toExpMatrix_one`,
  `TauCeti.RiordanGroup.toExpMatrix_injective`: the faithful matrix representation.
* `TauCeti.RiordanGroup.submatrix_toExpMatrix_mul`: the upper left `N × N` blocks multiply as the
  elements do.
* `TauCeti.RiordanGroup.toExpMatrix_inl`: the exponential matrices of the Appell subgroup.

## References

* L. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Section 6.1: p. 125, (6.1.5), p. 128, and
  Theorem 6.6, p. 134.

The development follows that of the ordinary matrices in
`TauCeti.Combinatorics.Enumerative.RiordanArray.Group`. The exponential representation and its
faithfulness are also formalized in B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/RiordanArray/Exponential.lean`.
-/

public section

open PowerSeries Finset

open scoped Nat

namespace TauCeti

namespace RiordanGroup

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The **exponential matrix** of an element `(d, h)` of the Riordan group, the exponential Riordan
array `[d, h]` with entries `n!/k! [tⁿ] d hᵏ`. -/
noncomputable def toExpMatrix (x : RiordanGroup A) : Matrix ℕ ℕ A :=
  expRiordanArray x.d x.h

/-- The exponential matrix of `(d, h)` is the exponential Riordan array `[d, h]`. -/
theorem toExpMatrix_def (x : RiordanGroup A) : x.toExpMatrix = expRiordanArray x.d x.h :=
  (rfl)

/-- **Conjugation by factorials** (Shapiro et al., Theorem 6.6): the exponential matrix and the
matrix of an element satisfy `k! [d, h]_{n,k} = n! (d, h)_{n,k}`. -/
theorem factorial_mul_toExpMatrix (x : RiordanGroup A) (n k : ℕ) :
    (k ! : A) * x.toExpMatrix n k = n ! * x.toMatrix n k := by
  rw [toExpMatrix_def, toMatrix_def, factorial_mul_expRiordanArray]

/-- The exponential matrix of an element of the Riordan group is lower triangular. -/
theorem toExpMatrix_eq_zero_of_lt (x : RiordanGroup A) {n k : ℕ} (hnk : n < k) :
    x.toExpMatrix n k = 0 :=
  expRiordanArray_eq_zero_of_lt x.d x.constantCoeff_h hnk

/-- The exponential matrix and the matrix of an element have the same diagonal. -/
theorem toExpMatrix_self (x : RiordanGroup A) (n : ℕ) : x.toExpMatrix n n = x.toMatrix n n := by
  rw [toExpMatrix_def, toMatrix_def, expRiordanArray_self x.d x.constantCoeff_h,
    riordanArray_self x.d x.constantCoeff_h]

/-- The diagonal entries of the exponential matrix of an element of the Riordan group are units. -/
theorem isUnit_toExpMatrix_self (x : RiordanGroup A) (n : ℕ) : IsUnit (x.toExpMatrix n n) := by
  rw [toExpMatrix_self]
  exact x.isUnit_toMatrix_self n

/-- The exponential matrix of a product is the product of the exponential matrices (Shapiro et al.,
p. 125). The sums are finite because the matrices are lower triangular. -/
theorem toExpMatrix_mul (x y : RiordanGroup A) (n k : ℕ) :
    (x * y).toExpMatrix n k = ∑ j ∈ range (n + 1), x.toExpMatrix n j * y.toExpMatrix j k := by
  simp only [toExpMatrix_def, d_mul, h_mul]
  exact (sum_expRiordanArray_mul_expRiordanArray _ _ _ x.constantCoeff_h n k).symm

/-- The exponential matrix of the identity `(1, t)` is the identity matrix. -/
@[simp]
theorem toExpMatrix_one : (1 : RiordanGroup A).toExpMatrix = 1 := by
  rw [toExpMatrix_def, d_one, h_one, expRiordanArray_one_X]

/-- An element of the Riordan group is determined by its exponential matrix. -/
theorem toExpMatrix_injective :
    Function.Injective (toExpMatrix : RiordanGroup A → Matrix ℕ ℕ A) := by
  intro x y hxy
  refine toMatrix_injective (Matrix.ext fun n k ↦ ?_)
  refine (isUnit_natCast_of_ne_zero ℚ n.factorial_ne_zero).mul_left_cancel ?_
  rw [← factorial_mul_toExpMatrix, ← factorial_mul_toExpMatrix, hxy]

/-- **Truncation**: the upper left `N × N` blocks of the exponential matrices multiply as the
elements of the Riordan group do. -/
theorem submatrix_toExpMatrix_mul (N : ℕ) (x y : RiordanGroup A) :
    (x * y).toExpMatrix.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      x.toExpMatrix.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) *
        y.toExpMatrix.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) :=
  Matrix.IsLowerTriangular.submatrix_val_eq_mul (fun _ _ h ↦ x.toExpMatrix_eq_zero_of_lt h)
    (x.toExpMatrix_mul y) N Fin.val

/-- The exponential matrix of the Appell element `(u, t)` of a unit `u` has entries
`(n choose k) (n - k)! [tⁿ⁻ᵏ] u`. -/
theorem toExpMatrix_inl (u : A⟦X⟧ˣ) (n k : ℕ) :
    RiordanGroup.toExpMatrix (SemidirectProduct.inl u : RiordanGroup A) n k =
      n.choose k * ((n - k)! * coeff (n - k) (u : A⟦X⟧)) := by
  rw [toExpMatrix_def, d_inl, h_inl, expRiordanArray_X]

end RiordanGroup

end TauCeti
