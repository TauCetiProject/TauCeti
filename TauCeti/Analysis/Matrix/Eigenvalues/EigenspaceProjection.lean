/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Eigenbasis
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Orthogonal projections onto the eigenspaces of a Hermitian matrix

For a Hermitian matrix `A` over `ℝ` or `ℂ`, acting on Euclidean space through
`Matrix.toEuclideanLin`, the orthogonal projection `P_μ` onto the eigenspace of `μ` keeps the
components of a vector along the vectors of Mathlib's orthonormal eigenvector basis
`hA.eigenvectorBasis` with eigenvalue `μ`. The projections onto the eigenspaces of the distinct
eigenvalues sum to the identity, and `Aʰ = ∑_μ μʰ P_μ`.

The matrix `Matrix.IsHermitian.eigenspaceProjection` also gives the resolvent expansion
`(t I - A)⁻¹ = ∑_μ (t - μ)⁻¹ P_μ` off the spectrum.

## Main results

* `Matrix.IsHermitian.starProjection_eigenspace_toEuclideanLin_apply`: the projection onto the
  eigenspace of `μ`, in the orthonormal eigenvector basis.
* `Matrix.IsHermitian.sum_starProjection_eigenspace_toEuclideanLin_apply`: resolution of the
  identity, `∑_μ P_μ v = v`, over any finset containing every eigenvalue.
* `Matrix.IsHermitian.toEuclideanLin_pow_apply_eq_sum`: spectral decomposition of the powers,
  `Aʰ v = ∑_μ μʰ P_μ v`, over any finset containing every eigenvalue.
* `Matrix.IsHermitian.toEuclideanLin_eigenspaceProjection`: the matrix `∑ vᵢ vᵢᴴ`, over the
  eigenvector basis vectors with eigenvalue `μ`, is the matrix of the projection.
* `Matrix.IsHermitian.sum_eigenspaceProjection`,
  `Matrix.IsHermitian.pow_eq_sum_eigenspaceProjection`: the resolution of the identity and the
  decomposition of the powers, as identities of matrices.
* `Matrix.IsHermitian.inv_smul_one_sub_eq_sum_eigenspaceProjection`: the resolvent expansion.
* `Matrix.IsHermitian.mulVec_cfc_indicator_singleton_eq_self_iff`,
  `Matrix.IsHermitian.range_mulVecLin_cfc_indicator_singleton`: fixed-vector and range
  characterizations of `cfc ({μ}.indicator 1) A`.
* `Matrix.IsHermitian.mul_cfc_indicator_zero`, `Matrix.IsHermitian.cfc_indicator_zero_mul`,
  `Matrix.IsHermitian.mulVec_cfc_indicator_zero_eq_self_iff`,
  `Matrix.IsHermitian.range_mulVecLin_cfc_indicator_zero`,
  `Matrix.IsHermitian.cfc_indicator_zero_ne_zero_iff_zero_mem_spectrum`: kernel-projector
  properties of `cfc ({0}.indicator 1) A`.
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

/-- The matrix of the orthogonal projection onto the eigenspace of `μ`. -/
noncomputable def eigenspaceProjection (hA : A.IsHermitian) (μ : ℝ) : Matrix ι ι 𝕜 :=
  ∑ i with hA.eigenvalues i = μ,
    vecMulVec ⇑(hA.eigenvectorBasis i) (star ⇑(hA.eigenvectorBasis i))

/-- The spectral projection is the sum of the rank-one projections for `μ`. -/
theorem eigenspaceProjection_def (hA : A.IsHermitian) (μ : ℝ) :
    hA.eigenspaceProjection μ = ∑ i with hA.eigenvalues i = μ,
      vecMulVec ⇑(hA.eigenvectorBasis i) (star ⇑(hA.eigenvectorBasis i)) := (rfl)

/-- Each entry of the spectral projection is a sum over the eigenvectors for `μ`. -/
theorem eigenspaceProjection_apply (hA : A.IsHermitian) (μ : ℝ) (x y : ι) :
    hA.eigenspaceProjection μ x y =
      ∑ i with hA.eigenvalues i = μ,
        hA.eigenvectorBasis i x * star (hA.eigenvectorBasis i y) := by
  simp only [eigenspaceProjection_def, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]

/-- The eigenspace projection is the spectral projector for the singleton `{μ}`. -/
theorem eigenspaceProjection_eq_cfc_indicator (hA : A.IsHermitian) (μ : ℝ) :
    hA.eigenspaceProjection μ = _root_.cfc (Set.indicator {μ} (1 : ℝ → ℝ)) A := by
  ext x y
  rw [hA.eigenspaceProjection_apply, hA.cfc_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hA.eigenvalues i = μ <;> simp [hi, eigenvectorUnitary_apply]

/-- Each eigenspace projection is self-adjoint and idempotent. -/
theorem isStarProjection_eigenspaceProjection (hA : A.IsHermitian) (μ : ℝ) :
    IsStarProjection (hA.eigenspaceProjection μ) := by
  rw [hA.eigenspaceProjection_eq_cfc_indicator]
  exact TauCeti.isStarProjection_cfc_indicator A _

/-- Projections onto distinct eigenspaces are orthogonal. -/
@[simp]
theorem eigenspaceProjection_mul_eigenspaceProjection_of_ne (hA : A.IsHermitian)
    {μ ν : ℝ} (h : μ ≠ ν) : hA.eigenspaceProjection μ * hA.eigenspaceProjection ν = 0 := by
  rw [hA.eigenspaceProjection_eq_cfc_indicator, hA.eigenspaceProjection_eq_cfc_indicator,
    TauCeti.cfc_indicator_mul_cfc_indicator A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _), Set.singleton_inter_of_notMem h]
  simp

/-- The spectral projection represents the orthogonal projection onto the `μ`-eigenspace. -/
theorem toEuclideanLin_eigenspaceProjection (hA : A.IsHermitian) (μ : ℝ) :
    toEuclideanLin (hA.eigenspaceProjection μ) =
      ((eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection :
        EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) := by
  rw [hA.eigenspaceProjection_eq_cfc_indicator, hA.toEuclideanLin_cfc_indicator,
    Module.End.pointSpectralSubspace_singleton]

/-- The spectral projection vanishes outside the real spectrum. -/
@[simp]
theorem eigenspaceProjection_eq_zero_of_notMem_spectrum (hA : A.IsHermitian) {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) : hA.eigenspaceProjection μ = 0 := by
  rw [hA.spectrum_real_eq_range_eigenvalues] at hμ
  have h : ∀ i, hA.eigenvalues i ≠ μ := fun i hi ↦ hμ ⟨i, hi⟩
  simp [eigenspaceProjection_def, h]

/-- A Hermitian matrix acts by `μ` on the range of its spectral projection at `μ`. -/
@[simp]
theorem mul_eigenspaceProjection (hA : A.IsHermitian) (μ : ℝ) :
    A * hA.eigenspaceProjection μ = (μ : 𝕜) • hA.eigenspaceProjection μ := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  rw [toLpLin_mul_same, map_smul, LinearMap.comp_apply, LinearMap.smul_apply,
    hA.toEuclideanLin_eigenspaceProjection, ContinuousLinearMap.coe_coe]
  exact mem_eigenspace_iff.mp (Submodule.starProjection_apply_mem _ v)

/-- Right multiplication by the Hermitian matrix scales its spectral projection by `μ`. -/
@[simp]
theorem eigenspaceProjection_mul (hA : A.IsHermitian) (μ : ℝ) :
    hA.eigenspaceProjection μ * A = (μ : 𝕜) • hA.eigenspaceProjection μ := by
  rw [← hA.mul_eigenspaceProjection, hA.eigenspaceProjection_eq_cfc_indicator]
  exact ((Commute.refl A).cfc_real _).eq

/-- The spectral projections sum to the identity over any finite set containing every
eigenvalue of a Hermitian matrix. -/
theorem sum_eigenspaceProjection (hA : A.IsHermitian) {s : Finset ℝ}
    (hs : ∀ i, hA.eigenvalues i ∈ s) :
    ∑ μ ∈ s, hA.eigenspaceProjection μ = 1 := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  simp_rw [map_sum, LinearMap.sum_apply, hA.toEuclideanLin_eigenspaceProjection,
    ContinuousLinearMap.coe_coe, toLpLin_one, LinearMap.id_apply]
  exact hA.sum_starProjection_eigenspace_toEuclideanLin_apply hs v

/-- **Spectral decomposition of the powers of a Hermitian matrix**, as an identity of matrices:
`Aʰ = ∑ μʰ • P_μ`, over any finset of reals containing every eigenvalue. -/
theorem pow_eq_sum_eigenspaceProjection (hA : A.IsHermitian) {s : Finset ℝ}
    (hs : ∀ i, hA.eigenvalues i ∈ s) (h : ℕ) :
    A ^ h = ∑ μ ∈ s, (μ : 𝕜) ^ h • hA.eigenspaceProjection μ := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  simp_rw [hA.toEuclideanLin_pow_apply_eq_sum hs, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, hA.toEuclideanLin_eigenspaceProjection, ContinuousLinearMap.coe_coe]

/-- The weighted sum of spectral projections is a right inverse of `t I - A`. -/
theorem smul_one_sub_mul_sum_eigenspaceProjection (hA : A.IsHermitian) {t : 𝕜}
    (ht : t ∉ spectrum 𝕜 A) :
    (t • 1 - A) * ∑ μ ∈ univ.image hA.eigenvalues,
      (t - μ)⁻¹ • hA.eigenspaceProjection μ = 1 := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ μ ∈ univ.image hA.eigenvalues, hA.eigenspaceProjection μ := by
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hμ
      have h : t - (hA.eigenvalues i : 𝕜) ≠ 0 := by
        apply sub_ne_zero.mpr
        rintro rfl
        exact ht (hA.spectrum_eq_image_range ▸ Set.mem_image_of_mem _ (Set.mem_range_self i))
      rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        hA.mul_eigenspaceProjection, ← sub_smul, inv_smul_smul₀ h]
    _ = 1 := hA.sum_eigenspaceProjection fun i ↦ mem_image_of_mem _ (mem_univ i)

/-- The resolvent of a Hermitian matrix as a sum over its distinct eigenvalues. -/
theorem inv_smul_one_sub_eq_sum_eigenspaceProjection (hA : A.IsHermitian) {t : 𝕜}
    (ht : t ∉ spectrum 𝕜 A) :
    (t • 1 - A)⁻¹ = ∑ μ ∈ univ.image hA.eigenvalues,
      (t - μ)⁻¹ • hA.eigenspaceProjection μ :=
  inv_eq_right_inv (hA.smul_one_sub_mul_sum_eigenspaceProjection ht)

/-- A Hermitian matrix annihilates its zero-eigenspace projector on the left. -/
theorem mul_cfc_indicator_zero (hA : A.IsHermitian) :
    A * _root_.cfc (Set.indicator {0} (1 : ℝ → ℝ)) A = 0 := by
  rw [← hA.eigenspaceProjection_eq_cfc_indicator 0, hA.mul_eigenspaceProjection 0,
    RCLike.ofReal_zero, zero_smul]

/-- A Hermitian matrix annihilates its zero-eigenspace projector on the right. -/
theorem cfc_indicator_zero_mul (hA : A.IsHermitian) :
    _root_.cfc (Set.indicator {0} (1 : ℝ → ℝ)) A * A = 0 := by
  rw [← hA.eigenspaceProjection_eq_cfc_indicator 0, hA.eigenspaceProjection_mul 0,
    RCLike.ofReal_zero, zero_smul]

/-- A vector is fixed by the `μ`-eigenspace projector of a Hermitian matrix iff it lies in the
`μ`-eigenspace of that matrix. -/
theorem mulVec_cfc_indicator_singleton_eq_self_iff (hA : A.IsHermitian) (μ : ℝ) (v : ι → 𝕜) :
    _root_.cfc (Set.indicator {μ} (1 : ℝ → ℝ)) A *ᵥ v = v ↔ A *ᵥ v = (μ : 𝕜) • v := by
  have hP : toEuclideanLin (_root_.cfc (Set.indicator {μ} (1 : ℝ → ℝ)) A) (WithLp.toLp 2 v) =
      WithLp.toLp 2 v ↔ toEuclideanLin A (WithLp.toLp 2 v) = (μ : 𝕜) • WithLp.toLp 2 v := by
    rw [← hA.eigenspaceProjection_eq_cfc_indicator μ, hA.toEuclideanLin_eigenspaceProjection μ,
      ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff, mem_eigenspace_iff]
  simpa only [toLpLin_toLp, ← WithLp.toLp_smul,
    (WithLp.toLp_injective 2 (V := ι → 𝕜)).eq_iff] using hP

/-- The range of the `μ`-eigenspace projector of a Hermitian matrix is its `μ`-eigenspace. -/
theorem range_mulVecLin_cfc_indicator_singleton (hA : A.IsHermitian) (μ : ℝ) :
    LinearMap.range (_root_.cfc (Set.indicator {μ} (1 : ℝ → ℝ)) A).mulVecLin =
      eigenspace A.mulVecLin (μ : 𝕜) := by
  ext v
  have hP := TauCeti.isStarProjection_cfc_indicator A ({μ} : Set ℝ)
  simpa only [LinearMap.IsIdempotentElem.mem_range_iff (hP.isIdempotentElem.mulVecBilin 𝕜 𝕜),
    mulVecBilin_apply, mem_eigenspace_iff, mulVecLin_apply] using
    hA.mulVec_cfc_indicator_singleton_eq_self_iff μ v

/-- A vector is fixed by the zero-eigenspace projector of a Hermitian matrix iff it lies in the
kernel of that matrix. -/
theorem mulVec_cfc_indicator_zero_eq_self_iff (hA : A.IsHermitian) (v : ι → 𝕜) :
    _root_.cfc (Set.indicator {0} (1 : ℝ → ℝ)) A *ᵥ v = v ↔ A *ᵥ v = 0 := by
  simpa only [RCLike.ofReal_zero, zero_smul] using
    hA.mulVec_cfc_indicator_singleton_eq_self_iff 0 v

/-- The range of the zero-eigenspace projector of a Hermitian matrix is its kernel. -/
theorem range_mulVecLin_cfc_indicator_zero (hA : A.IsHermitian) :
    LinearMap.range (_root_.cfc (Set.indicator {0} (1 : ℝ → ℝ)) A).mulVecLin =
      LinearMap.ker A.mulVecLin := by
  simpa only [RCLike.ofReal_zero, eigenspace_zero] using
    hA.range_mulVecLin_cfc_indicator_singleton 0

/-- The zero-eigenspace projector of a Hermitian matrix is nonzero iff `0` lies in its real
spectrum. -/
theorem cfc_indicator_zero_ne_zero_iff_zero_mem_spectrum (hA : A.IsHermitian) :
    _root_.cfc (Set.indicator {0} (1 : ℝ → ℝ)) A ≠ 0 ↔ (0 : ℝ) ∈ spectrum ℝ A :=
  TauCeti.cfc_indicator_singleton_ne_zero_iff A hA.isSelfAdjoint
    (A.finite_real_spectrum.continuousOn _)

end Matrix.IsHermitian
