/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Lp.PiLp.Expansion

/-!
# The matrix of a linear isometry equivalence of real Euclidean spaces

Write `aₖᵢ = (A eᵢ)ₖ` for the matrix of a linear isometry equivalence `A` of real Euclidean spaces
in the standard bases `eᵢ`. Since `A` preserves inner products, `a` is an orthogonal matrix: its
transpose is the matrix of `A⁻¹`, and its columns and its rows are orthonormal. The columns are
orthonormal already when `A` is only a linear isometry. These are the coordinate identities used
when a rotation of `ℝⁿ` acts on tensors written in the standard basis, such as the coefficients of
a metric.

## Main results

* `LinearIsometryEquiv.apply_single_apply_eq_symm_apply_single`: `aₖᵢ = (A⁻¹ eₖ)ᵢ`, the transpose
  of `a` is the matrix of `A⁻¹`.
* `LinearIsometry.sum_apply_single_mul_apply_single`: the columns of `a` are orthonormal,
  `Σₖ aₖᵢ aₖⱼ = δᵢⱼ`; this needs only a linear isometry, not an equivalence.
* `LinearIsometryEquiv.sum_apply_single_mul_apply_single_transpose`: the rows of `a` are
  orthonormal, `Σᵢ aₖᵢ aₗᵢ = δₖₗ`.
-/

public section

namespace LinearIsometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The columns of the matrix `aₖᵢ = (A eᵢ)ₖ` of a linear isometry `A` of real Euclidean spaces
are orthonormal: `Σₖ aₖᵢ aₖⱼ = ⟪A eᵢ, A eⱼ⟫ = δᵢⱼ`. -/
theorem sum_apply_single_mul_apply_single
    (A : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ κ) (i j : ι) :
    ∑ k, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) k =
      if i = j then 1 else 0 := by
  have h := A.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left, PiLp.single_apply] at h
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end LinearIsometry

namespace LinearIsometryEquiv

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The matrix `aₖᵢ = (A eᵢ)ₖ` of a linear isometry equivalence `A` of real Euclidean spaces has
transpose the matrix of `A⁻¹`: `aₖᵢ = ⟪A eᵢ, eₖ⟫ = ⟪eᵢ, A⁻¹ eₖ⟫`. -/
theorem apply_single_apply_eq_symm_apply_single [DecidableEq κ]
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (i : ι) (k : κ) :
    A (EuclideanSpace.single i 1) k = A.symm (EuclideanSpace.single k 1) i := by
  have h := A.inner_map_eq_flip (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul, conj_trivial] using h

/-- The rows of the matrix `aₖᵢ = (A eᵢ)ₖ` of a linear isometry equivalence `A` of real Euclidean
spaces are orthonormal: `Σᵢ aₖᵢ aₗᵢ = δₖₗ`, as the rows of `a` are the columns of the matrix of
`A⁻¹` (`LinearIsometryEquiv.apply_single_apply_eq_symm_apply_single`). -/
theorem sum_apply_single_mul_apply_single_transpose [DecidableEq κ]
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (k l : κ) :
    ∑ i, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single i 1) l =
      if k = l then 1 else 0 := by
  simp only [A.apply_single_apply_eq_symm_apply_single _ k,
    A.apply_single_apply_eq_symm_apply_single _ l]
  exact A.symm.toLinearIsometry.sum_apply_single_mul_apply_single k l

/-- Orthogonal contraction of a 3-tensor `F r s t` against row-orthonormal factors `a r i * a s i`
and the rotated radial vector `a t j * (x j / ‖x‖)`. -/
theorem sum_mul_apply_single_mul_apply_single_mul_div_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (F : ι → ι → ι → ℝ) :
    ∑ j, (∑ i, ∑ r, ∑ s, ∑ t,
        F r s t * A (EuclideanSpace.single i 1) r * A (EuclideanSpace.single i 1) s *
          A (EuclideanSpace.single j 1) t) * (x j / ‖x‖) =
      ∑ t, (∑ r, F r r t) * (A x t / ‖x‖) := by
  have hrows (j : ι) :
      ∑ i, ∑ r, ∑ s, ∑ t, F r s t * A (EuclideanSpace.single i 1) r *
          A (EuclideanSpace.single i 1) s * A (EuclideanSpace.single j 1) t =
        ∑ t, (∑ r, F r r t) * A (EuclideanSpace.single j 1) t := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun t r ↦ F r r t * A (EuclideanSpace.single j 1) t)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    have hrow (s : ι) :
        ∑ i, ∑ t, F r s t * A (EuclideanSpace.single i 1) r *
            A (EuclideanSpace.single i 1) s * A (EuclideanSpace.single j 1) t =
          ∑ t, F r s t * (if r = s then 1 else 0) * A (EuclideanSpace.single j 1) t := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_mul, ← A.sum_apply_single_mul_apply_single_transpose, Finset.mul_sum]
      simp only [mul_assoc]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    simp [mul_ite, ite_mul]
  have hvec (t : ι) :
      ∑ j, A (EuclideanSpace.single j 1) t * (x j / ‖x‖) = A x t / ‖x‖ := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    simpa [mul_comm] using congrArg (· / ‖x‖)
      (A.toLinearMap.apply_apply_eq_sum_mul_apply_single x t).symm
  simp_rw [hrows, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← hvec, Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

end LinearIsometryEquiv
