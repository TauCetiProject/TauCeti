/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Unitary triangular matrices over `ℝ` and `ℂ`

The algebraic API for triangular matrices lives in `TauCeti.LinearAlgebra.Matrix.Triangular`. This
file adds the fact about them that needs the order on an `RCLike` field: a unitary upper
triangular matrix with positive diagonal is the identity. In Lie-theoretic language the unitary
group meets the upper triangular matrices with positive diagonal only in `1`, the identity
`K ∩ A N = 1` behind the uniqueness of the Iwasawa decomposition, the `QR` factorization and the
Cholesky factorization.

## Main results

* `Matrix.IsUpperTriangular.eq_one_of_mem_unitaryGroup`: a unitary upper triangular matrix with
  positive diagonal is the identity.
* `Matrix.IsUpperTriangular.eq_of_conjTranspose_mul_self_eq`: an upper triangular matrix `R` with
  positive diagonal is determined by `Rᴴ * R` (uniqueness of the Cholesky factorization).
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **A unitary upper triangular matrix with positive diagonal is the identity.** Over `ℝ` or `ℂ`,
the unitary group meets the group of upper triangular matrices with positive diagonal only in the
identity: this is `K ∩ A N = 1` in the Iwasawa decomposition. -/
theorem IsUpperTriangular.eq_one_of_mem_unitaryGroup {M : Matrix ι ι 𝕜}
    (hM : M.IsUpperTriangular) (hMU : M ∈ unitaryGroup ι 𝕜) (hpos : ∀ i, 0 < M i i) : M = 1 := by
  have hright : M * star M = 1 := mem_unitaryGroup_iff.1 hMU
  let _ : Invertible M := invertibleOfRightInverse M (star M) hright
  -- `star M` is the inverse of `M`, so it is upper triangular as `M` is
  have hstar : (star M).IsUpperTriangular := by
    rw [← inv_eq_right_inv hright]
    exact blockTriangular_inv_of_blockTriangular hM
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [one_apply_ne hij.ne]
    simpa [star_apply] using hstar hij
  · obtain ⟨r, hr, hri⟩ := RCLike.pos_iff_exists_ofReal.1 (hpos i)
    have h : M i i * star (M i i) = 1 := by
      rw [← star_apply, ← mul_apply_diag_of_isUpperTriangular hM hstar, hright, one_apply_eq]
    rw [← hri, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_one,
      RCLike.ofReal_inj] at h
    rw [one_apply_eq, ← hri, ← RCLike.ofReal_one, RCLike.ofReal_inj]
    rcases mul_self_eq_one_iff.1 h with h | h
    · exact h
    · linarith
  · rw [one_apply_ne hij.ne', hM hij]

/-- **Uniqueness of the Cholesky factorization.** Over `ℝ` or `ℂ`, an upper triangular matrix with
positive diagonal is determined by its Gram matrix `Rᴴ * R`. -/
theorem IsUpperTriangular.eq_of_conjTranspose_mul_self_eq {R S : Matrix ι ι 𝕜}
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hSpos : ∀ i, 0 < S i i) (h : Rᴴ * R = Sᴴ * S) : R = S := by
  have hd : IsUnit R.det := isUnit_iff_ne_zero.mpr (hR.det_ne_zero_iff.mpr fun i ↦ (hRpos i).ne')
  let _ : Invertible R := invertibleOfIsUnitDet R hd
  have hRinv : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR
  -- `S * R⁻¹` is unitary and upper triangular with positive diagonal
  have hU : S * R⁻¹ ∈ unitaryGroup ι 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    calc (S * R⁻¹)ᴴ * (S * R⁻¹) = R⁻¹ᴴ * (Sᴴ * S) * R⁻¹ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (R * R⁻¹)ᴴ * (R * R⁻¹) := by
          rw [← h]
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv R hd, conjTranspose_one, Matrix.one_mul]
  have hpos (i : ι) : 0 < (S * R⁻¹) i i := by
    rw [mul_apply_diag_of_isUpperTriangular hS hRinv,
      eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hR i)]
    exact mul_pos (hSpos i) (RCLike.inv_pos_of_pos (hRpos i))
  have hone : S * R⁻¹ = 1 :=
    IsUpperTriangular.eq_one_of_mem_unitaryGroup (hS.mul hRinv) hU hpos
  calc R = S * R⁻¹ * R := by rw [hone, Matrix.one_mul]
    _ = S := by rw [Matrix.mul_assoc, nonsing_inv_mul R hd, Matrix.mul_one]

end Matrix
