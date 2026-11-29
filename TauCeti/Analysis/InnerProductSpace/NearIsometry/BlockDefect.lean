/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NearIsometry.Basic
public import TauCeti.Analysis.Matrix.FrobeniusBlocks

/-!
# From amplitude blocks to compression errors

In an unfolded Poincaré calculation the entries of the compression `P† U P` are normalized
amplitudes, with an orthonormal basis indexed by classes and coefficient coordinates. The
squared Frobenius error of the compression relative to a model operator is then the sum of the
squared norms of the residual blocks, times the square of the normalizing factor. At the identity,
subtracting the identity contribution in every block gives a bound on the near-isometry defect.

The normalization is that of `New.Filling.HasAmplitudeBlocks` and
`New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le` in
`grh/src/New/Spanning/Unfolding/Moments.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace LinearMap

variable {𝕜 S T C I : Type*} [RCLike 𝕜]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [Fintype C] [Fintype I]

/-- If the matrix coefficients of a compression minus a model operator are the entries of
scaled residual blocks, its squared Frobenius error is the scaled sum of the block energies.
The entries pair the translated column vector with the row vector, in that order.
The operator being compressed need not preserve norms. -/
theorem sq_frobenius_compression_sub_eq_sum_blocks [FiniteDimensional 𝕜 T] (P : S →ₗ[𝕜] T)
    (b : OrthonormalBasis (C × I) 𝕜 S) (U : T →ₗ[𝕜] T) (Q : S →ₗ[𝕜] S)
    (z : 𝕜) (A : C → C → Matrix I I 𝕜)
    (hA : ∀ c d i j, ⟪U (P (b (d, j))), P (b (c, i))⟫_𝕜 - ⟪Q (b (d, j)), b (c, i)⟫_𝕜 =
      z • A c d i j) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 S S (P.adjoint ∘ₗ U ∘ₗ P - Q) ^ 2 =
      ‖z‖ ^ 2 * ∑ c, ∑ d, ‖A c d‖ ^ 2 := by
  classical
  rw [← LinearMap.frobenius_norm_toMatrix _ b b, Matrix.frobenius_norm_sq_eq_sum_submatrix_prod]
  have hblock (c d : C) :
      ((P.adjoint ∘ₗ U ∘ₗ P - Q).toMatrix b.toBasis b.toBasis).submatrix
        (Prod.mk c) (Prod.mk d) = (z • A c d).map star := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.smul_apply, toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rw [LinearMap.sub_apply, inner_sub_right, comp_apply, adjoint_inner_right, comp_apply]
    have h := congrArg star (hA c d i j)
    rw [star_sub] at h
    simpa only [← starRingEnd_apply, inner_conj_symm] using h
  simp_rw [hblock, Matrix.frobenius_norm_map_eq _ star norm_star,
    norm_smul, mul_pow, Finset.mul_sum]

/-- A bound on the residual amplitude blocks at the identity gives a near isometry, provided the
model blocks at the identity are the identity matrix. The normalization is already included in
the error budget, so this also works when amplitudes have been normalized to begin with. -/
theorem isNearIsometry_of_normalized_gram_blocks (P : S →ₗ[𝕜] T)
    (b : OrthonormalBasis (C × I) 𝕜 S) (z : 𝕜) (A : C → C → Matrix I I 𝕜)
    (hA : ∀ c d i j, ⟪P (b (d, j)), P (b (c, i))⟫_𝕜 - ⟪b (d, j), b (c, i)⟫_𝕜 =
      z • A c d i j) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ‖z‖ ^ 2 * (∑ c, ∑ d, ‖A c d‖ ^ 2) ≤ ε ^ 2 * Module.finrank 𝕜 S) :
    P.IsNearIsometry ε := by
  have happ (x : S) : (P.rangeRestrict x : T) = P x :=
    LinearMap.congr_fun (subtype_comp_rangeRestrict P) x
  have hR : P.rangeRestrict.IsNearIsometry ε := by
    apply isNearIsometry_of_sq_frobenius_le hε
    have h := P.rangeRestrict.sq_frobenius_compression_sub_eq_sum_blocks b
      (LinearMap.id : P.range →ₗ[𝕜] P.range) 1 z A (by
        simpa only [id_apply, one_apply_eq_self, Submodule.coe_inner, happ] using hA)
    rw [id_comp] at h
    exact h.trans_le hbound
  simpa only [Submodule.subtypeₗᵢ_toLinearMap, subtype_comp_rangeRestrict] using
    hR.linearIsometry_comp P.range.subtypeₗᵢ

end LinearMap
