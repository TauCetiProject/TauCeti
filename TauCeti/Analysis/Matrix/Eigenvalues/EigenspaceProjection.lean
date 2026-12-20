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
eigenvalues sum to the identity, `Aʰ = ∑_μ μʰ P_μ`, and off the spectrum
`(A - z)⁻¹ = ∑_μ (μ - z)⁻¹ P_μ`.

## Main results

* `Matrix.IsHermitian.starProjection_eigenspace_toEuclideanLin_apply`: the projection onto the
  eigenspace of `μ`, in the orthonormal eigenvector basis.
* `Matrix.IsHermitian.toEuclideanLin_sum_vecMulVec_eigenvectorBasis`: the matrix `∑ vᵢ vᵢᴴ`, over
  the eigenvector basis vectors with eigenvalue `μ`, is the matrix of the projection.
* `Matrix.IsHermitian.sum_starProjection_eigenspace_toEuclideanLin_apply`: resolution of the
  identity, `∑_μ P_μ v = v`, over any finset containing every eigenvalue.
* `Matrix.IsHermitian.toEuclideanLin_pow_apply_eq_sum`: spectral decomposition of the powers,
  `Aʰ v = ∑_μ μʰ P_μ v`, over any finset containing every eigenvalue.
* `Matrix.IsHermitian.toEuclideanLin_inv_sub_smul_one_apply_eq_sum`: spectral decomposition of the
  resolvent, `(A - z)⁻¹ v = ∑_μ (μ - z)⁻¹ P_μ v` for `z` outside the spectrum, over any finset
  containing every eigenvalue.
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
  simpa [Finset.sum_image fun _ _ _ _ h ↦ RCLike.ofReal_injective h] using
    hA.eigenvectorBasis.sum_starProjection_eigenspace_apply_of_eigenbasis
      hA.toEuclideanLin_eigenvectorBasis (fun i ↦ Finset.mem_image_of_mem _ (hs i)) v

/-- **Spectral decomposition of the powers of a Hermitian matrix.** `Aʰ v = ∑ μʰ • P_μ v`, where
`P_μ` is the orthogonal projection onto the eigenspace of `μ`, over any finset of reals containing
every eigenvalue. -/
theorem toEuclideanLin_pow_apply_eq_sum (hA : A.IsHermitian) {s : Finset ℝ}
    (hs : ∀ i, hA.eigenvalues i ∈ s) (h : ℕ) (v : EuclideanSpace 𝕜 ι) :
    toEuclideanLin (A ^ h) v =
      ∑ μ ∈ s, (μ : 𝕜) ^ h • (eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v := by
  simpa [toLpLin_pow, Finset.sum_image fun _ _ _ _ h ↦ RCLike.ofReal_injective h] using
    hA.eigenvectorBasis.pow_apply_eq_sum_starProjection_eigenspace_of_eigenbasis
      hA.toEuclideanLin_eigenvectorBasis (fun i ↦ Finset.mem_image_of_mem _ (hs i)) h v

/-- **Spectral decomposition of the resolvent of a Hermitian matrix.** For `z` outside the
spectrum, `(A - z)⁻¹ v = ∑ (μ - z)⁻¹ • P_μ v`, where `P_μ` is the orthogonal projection onto the
eigenspace of `μ`, over any finset of reals containing every eigenvalue. -/
theorem toEuclideanLin_inv_sub_smul_one_apply_eq_sum (hA : A.IsHermitian) {s : Finset ℝ}
    (hs : ∀ i, hA.eigenvalues i ∈ s) {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) (v : EuclideanSpace 𝕜 ι) :
    toEuclideanLin (A - z • 1)⁻¹ v =
      ∑ μ ∈ s, ((μ : 𝕜) - z)⁻¹ • (eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v := by
  have hu : IsUnit (A - z • 1).det := by
    rw [← isUnit_iff_isUnit_det, ← neg_sub, IsUnit.neg_iff, ← Algebra.algebraMap_eq_smul_one]
    exact spectrum.notMem_iff.mp hz
  -- On the eigenspace of `μ`, the resolvent is multiplication by `(μ - z)⁻¹`.
  have key (μ : ℝ) : toEuclideanLin (A - z • 1)⁻¹
      ((eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v) =
        ((μ : 𝕜) - z)⁻¹ • (eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v := by
    set w := (eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
    have hAw : toEuclideanLin A w = (μ : 𝕜) • w :=
      mem_eigenspace_iff.mp (Submodule.starProjection_apply_mem _ v)
    have hzw : toEuclideanLin (A - z • 1) w = ((μ : 𝕜) - z) • w := by
      rw [map_sub, map_smul, LinearMap.sub_apply, hAw, LinearMap.smul_apply, toLpLin_one,
        LinearMap.id_apply, sub_smul]
    have hinv : toEuclideanLin (A - z • 1)⁻¹ (toEuclideanLin (A - z • 1) w) = w := by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul _ hu, toLpLin_one,
        LinearMap.id_apply]
    rcases eq_or_ne ((μ : 𝕜) - z) 0 with h0 | h0
    · rw [hzw, h0, zero_smul, map_zero] at hinv
      rw [← hinv, map_zero, smul_zero]
    · rw [eq_inv_smul_iff₀ h0, ← map_smul, ← hzw, hinv]
  conv_lhs => rw [← hA.sum_starProjection_eigenspace_toEuclideanLin_apply hs v, map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ key μ

end Matrix.IsHermitian
