/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NearIsometry.Basic

/-!
# From residual Gram blocks to near isometry

In an unfolded Poincaré calculation, the entries of `P† P` are normalized amplitudes in an
orthonormal basis indexed by classes and coefficient coordinates. A bound on the squared norms
of the residual blocks after subtracting the full identity gives a near-isometry estimate.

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

/-- A bound on the scaled Gram residuals gives a near isometry. The residuals subtract the
coefficients of the identity on the full product-indexed basis: the model block is the identity
for `c = d` and zero for `c ≠ d`. The error budget includes the normalization factor `‖z‖²`. -/
theorem isNearIsometry_of_sq_frobenius_gram_residual_le (P : S →ₗ[𝕜] T)
    (b : OrthonormalBasis (C × I) 𝕜 S) (z : 𝕜) (A : C → C → Matrix I I 𝕜)
    (hA : ∀ c d i j, ⟪P (b (d, j)), P (b (c, i))⟫_𝕜 - ⟪b (d, j), b (c, i)⟫_𝕜 =
      z • A c d i j) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ‖z‖ ^ 2 * (∑ c, ∑ d, ‖A c d‖ ^ 2) ≤ ε ^ 2 * Module.finrank 𝕜 S) :
    P.IsNearIsometry ε := by
  have hR : P.rangeRestrict.IsNearIsometry ε := by
    apply isNearIsometry_of_sq_frobenius_le hε
    have h := P.rangeRestrict.sq_frobenius_adjoint_comp_sub_eq_mul_sum_norm_sq b
      (LinearMap.id : P.range →ₗ[𝕜] P.range) 1 z A (by
        simpa only [id_apply, one_apply_eq_self, Submodule.coe_inner, rangeRestrict,
          codRestrict_apply] using hA)
    rw [id_comp] at h
    exact h.trans_le hbound
  simpa only [Submodule.subtypeₗᵢ_toLinearMap, subtype_comp_rangeRestrict] using
    hR.linearIsometry_comp P.range.subtypeₗᵢ

end LinearMap
