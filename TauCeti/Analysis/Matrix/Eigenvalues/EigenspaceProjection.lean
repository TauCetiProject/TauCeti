/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Eigenbasis
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Orthogonal projections onto the eigenspaces of a Hermitian matrix

For a Hermitian matrix `A` over `ℝ` or `ℂ`, acting on Euclidean space through
`Matrix.toEuclideanLin`, the orthogonal projection `P_μ` onto the eigenspace of `μ` keeps the
components of a vector along the vectors of Mathlib's orthonormal eigenvector basis
`hA.eigenvectorBasis` with eigenvalue `μ`. The projections onto the eigenspaces of the distinct
eigenvalues sum to the identity, and `Aʰ = ∑_μ μʰ P_μ`.

## Main results

* `Matrix.IsHermitian.starProjection_eigenspace_toEuclideanLin_apply`: the projection onto the
  eigenspace of `μ`, in the orthonormal eigenvector basis.
* `Matrix.IsHermitian.toEuclideanLin_sum_vecMulVec_eigenvectorBasis`: the matrix `∑ vᵢ vᵢᴴ`, over
  the eigenvector basis vectors with eigenvalue `μ`, is the matrix of the projection.
* `Matrix.IsHermitian.sum_starProjection_eigenspace_toEuclideanLin_apply`: resolution of the
  identity, `∑_μ P_μ v = v`, over any finset containing every eigenvalue.
* `Matrix.IsHermitian.toEuclideanLin_pow_apply_eq_sum`: spectral decomposition of the powers,
  `Aʰ v = ∑_μ μʰ P_μ v`, over any finset containing every eigenvalue.
-/

public section

open Finset Module.End
open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- The orthogonal projection onto the eigenspace of `μ` of a Hermitian matrix keeps the
components of a vector along the vectors of the orthonormal eigenvector basis with eigenvalue `μ`
and drops the others. -/
theorem starProjection_eigenspace_toEuclideanLin_apply (hA : A.IsHermitian) (μ : ℝ)
    (v : EuclideanSpace 𝕜 ι) :
    (eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v =
      ∑ i with hA.eigenvalues i = μ, ⟪hA.eigenvectorBasis i, v⟫_𝕜 • hA.eigenvectorBasis i := by
  rw [Finset.sum_filter]
  refine (hA.eigenvectorBasis.sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [hA.eigenvectorBasis.repr_starProjection_eigenspace_apply_of_eigenbasis
      hA.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_inj, ite_smul, zero_smul,
    OrthonormalBasis.repr_apply_apply]

/-- The matrix `∑ vᵢ vᵢᴴ`, over the vectors `vᵢ` of the orthonormal eigenvector basis with
eigenvalue `μ`, is the matrix of the orthogonal projection onto the eigenspace of `μ`. -/
theorem toEuclideanLin_sum_vecMulVec_eigenvectorBasis (hA : A.IsHermitian) (μ : ℝ) :
    toEuclideanLin (∑ i with hA.eigenvalues i = μ,
        vecMulVec ⇑(hA.eigenvectorBasis i) (star ⇑(hA.eigenvectorBasis i))) =
      ((eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection :
        EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) := by
  refine LinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.coe_coe, hA.starProjection_eigenspace_toEuclideanLin_apply]
  ext x
  simp only [toLpLin_apply, mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Resolution of the identity.** A vector is the sum of its orthogonal projections onto the
eigenspaces of a Hermitian matrix, over any finset of reals containing every eigenvalue. -/
theorem sum_starProjection_eigenspace_toEuclideanLin_apply (hA : A.IsHermitian) {s : Finset ℝ}
    (hs : ∀ i, hA.eigenvalues i ∈ s) (v : EuclideanSpace 𝕜 ι) :
    ∑ μ ∈ s, (eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v = v := by
  simp_rw [hA.starProjection_eigenspace_toEuclideanLin_apply]
  rw [Finset.sum_fiberwise_of_maps_to fun i _ ↦ hs i]
  exact hA.eigenvectorBasis.sum_repr' v

/-- **Spectral decomposition of the powers of a Hermitian matrix.** `Aʰ v = ∑ μʰ • P_μ v`, where
`P_μ` is the orthogonal projection onto the eigenspace of `μ`, over any finset of reals containing
every eigenvalue. -/
theorem toEuclideanLin_pow_apply_eq_sum (hA : A.IsHermitian) {s : Finset ℝ}
    (hs : ∀ i, hA.eigenvalues i ∈ s) (h : ℕ) (v : EuclideanSpace 𝕜 ι) :
    toEuclideanLin (A ^ h) v =
      ∑ μ ∈ s, (μ : 𝕜) ^ h • (eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v := by
  conv_lhs => rw [← hA.sum_starProjection_eigenspace_toEuclideanLin_apply hs v, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [toLpLin_pow]
  rcases eq_or_ne ((eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v) 0 with h0 | h0
  · rw [h0, map_zero, smul_zero]
  · exact (hasEigenvector_iff.mpr ⟨Submodule.starProjection_apply_mem _ v, h0⟩).pow_apply h

end Matrix.IsHermitian
