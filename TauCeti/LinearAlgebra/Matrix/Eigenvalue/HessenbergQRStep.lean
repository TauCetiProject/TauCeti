/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.QRIteration
public import TauCeti.LinearAlgebra.Matrix.Hessenberg
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The shifted QR step on Hessenberg matrices

A shifted QR step factors `H - k • 1 = Q * R` with `R` upper triangular and returns
`R * Q + k • 1`. When `R` is nonsingular, `Q = (H - k • 1) * R⁻¹` and the step is the similarity
`R * (H - k • 1) * R⁻¹ + k • 1` by an upper triangular matrix. Such a similarity keeps upper
Hessenberg form, and it multiplies the subdiagonal entry `H i j` by `R i i * R⁻¹ j j`, a unit, so
that it keeps unreduced Hessenberg form as well. This is why the QR algorithm is run on
Hessenberg matrices: the form is reduced to once and then kept by every step.

For these two facts the factor `Q` need not be unitary, and the entries may lie in any
commutative ring: only `IsUnit R.det` is used. Over a field it follows from the nonsingularity
of `H - k • 1 = Q * R`, that is, from `k` not being an eigenvalue of `H`. If `Q` is unitary, the
step is the unitary similarity `Qᴴ * H * Q`
(`TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul`), so that it keeps Hermitian matrices
Hermitian, and a Hermitian upper Hessenberg matrix is tridiagonal
(`Matrix.IsHermitian.isTridiagonal`).

The case of a singular `H - k • 1` (deflation) is not treated here.

## Main results

* `Matrix.IsUpperHessenberg.shiftedQRStep`: a shifted QR step with nonsingular triangular factor
  keeps upper Hessenberg form.
* `Matrix.IsUnreducedHessenberg.shiftedQRStep`: it keeps unreduced Hessenberg form.
* `Matrix.IsHermitian.shiftedQRStep`: a shifted QR step with unitary `Q` keeps Hermitian
  matrices Hermitian.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Section 6.6.5, p. 425, and Theorem (6.6.5.5), p. 428.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Proposition 4.5, p. 165.

The argument through the entries of `R * (H - k • 1) * R⁻¹` is adapted from B. Braams,
`lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/EigenvalueMethods/QRIteration.lean`, theorem `IsUnreducedHessenberg.shifted_qr_step`.
-/

public section

namespace Matrix

variable {m K : Type*} [Fintype m] [CommRing K] {H Q R : Matrix m m K}

/-- A shifted QR step `R * Q + k • 1` from `H - k • 1 = Q * R` with nonsingular `R` is the
similarity of `H` by `R`, in the form `R * ((H + -(k • 1)) * R⁻¹) + k • 1`. -/
private theorem shiftedQRStep_eq_mul_mul_inv [DecidableEq m] (k : K) (hQR : H - k • 1 = Q * R)
    (hdet : IsUnit R.det) : R * Q + k • 1 = R * ((H + -(k • 1)) * R⁻¹) + k • 1 := by
  rw [← sub_eq_add_neg, hQR, mul_nonsing_inv_cancel_right _ _ hdet]

section Order

variable [LinearOrder m] [SuccOrder m]

/-- **A shifted QR step keeps upper Hessenberg form.** If `H` is upper Hessenberg and
`H - k • 1 = Q * R` with `R` upper triangular and nonsingular, then `R * Q + k • 1` is upper
Hessenberg. The factor `Q` need not be unitary. -/
theorem IsUpperHessenberg.shiftedQRStep (hH : H.IsUpperHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R) (hdet : IsUnit R.det) :
    (R * Q + k • 1).IsUpperHessenberg := by
  have hk : (k • (1 : Matrix m m K)).IsUpperTriangular := blockTriangular_one.smul k
  have hRi : R⁻¹.IsUpperTriangular := by
    let _ : Invertible R := invertibleOfIsUnitDet R hdet
    exact blockTriangular_inv_of_blockTriangular hR
  rw [shiftedQRStep_eq_mul_mul_inv k hQR hdet]
  exact (hR.mul_isUpperHessenberg
    ((hH.add_isUpperTriangular hk.neg).mul_isUpperTriangular hRi)).add_isUpperTriangular hk

/-- **A shifted QR step keeps unreduced Hessenberg form.** If `H` is unreduced upper Hessenberg
and `H - k • 1 = Q * R` with `R` upper triangular and nonsingular, then `R * Q + k • 1` is
unreduced upper Hessenberg: its subdiagonal entries are those of `H` multiplied by the units
`R i i * R⁻¹ j j`. The factor `Q` need not be unitary. -/
theorem IsUnreducedHessenberg.shiftedQRStep (hH : H.IsUnreducedHessenberg) (k : K)
    (hR : R.IsUpperTriangular) (hQR : H - k • 1 = Q * R) (hdet : IsUnit R.det) :
    (R * Q + k • 1).IsUnreducedHessenberg := by
  have hk : (k • (1 : Matrix m m K)).IsUpperTriangular := blockTriangular_one.smul k
  obtain ⟨hRi, hd⟩ : R⁻¹.IsUpperTriangular ∧ ∀ i, R⁻¹ i i * R i i = 1 := by
    let _ : Invertible R := invertibleOfIsUnitDet R hdet
    exact ⟨blockTriangular_inv_of_blockTriangular hR, inv_apply_diag_mul_of_isUpperTriangular hR⟩
  have hRd (i : m) : IsUnit (R i i) := .of_mul_eq_one _ ((mul_comm _ _).trans (hd i))
  have hRid (i : m) : IsUnit (R⁻¹ i i) := .of_mul_eq_one _ (hd i)
  rw [shiftedQRStep_eq_mul_mul_inv k hQR hdet]
  exact (((hH.add_isUpperTriangular hk.neg).mul_isUpperTriangular hRi
    fun i _ ↦ (hRid i).isRegular.right).isUpperTriangular_mul hR
    fun i _ ↦ (hRd i).isRegular.left).add_isUpperTriangular hk

end Order

/-- **A shifted QR step keeps Hermitian matrices Hermitian.** If `H` is Hermitian and
`H - k • 1 = Q * R` with `Q` unitary, then `R * Q + k • 1 = Qᴴ * H * Q` is Hermitian. No
triangularity of `R` is needed. -/
theorem IsHermitian.shiftedQRStep [DecidableEq m] [StarRing K] (hH : H.IsHermitian) (k : K)
    (hQ : Q ∈ unitary (Matrix m m K)) (hQR : H - k • 1 = Q * R) :
    (R * Q + k • 1).IsHermitian := by
  rw [TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul k hQ hQR]
  exact isHermitian_conjTranspose_mul_mul Q hH

end Matrix
