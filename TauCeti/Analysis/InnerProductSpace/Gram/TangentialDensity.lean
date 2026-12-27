/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import TauCeti.Analysis.InnerProductSpace.Gram.Compression
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Real.Sqrt

/-!
# Metric tangential area density

The area factor of the metric `⟪x, A y⟫` on a finite-dimensional subspace is the square root of
the ratio of the Gram determinants of the restricted metric and the Euclidean metric. For
planes of a fixed dimension, this factor differs from one by at most a constant times
`‖A - 1‖` near the identity. The neighborhood and constant depend only on the plane dimension.
-/

public noncomputable section

open ContinuousLinearMap Module
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti

/-- For planes of a fixed dimension, the tangential metric area density differs from one by
at most a constant times the operator-norm distance of the metric from the identity. The
neighborhood of the identity and the constant depend only on the plane dimension. -/
theorem exists_pos_abs_sqrt_detRatio_sub_one_le (r : ℕ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (S : Submodule ℝ E) [FiniteDimensional ℝ S], finrank ℝ S = r →
          ∀ A : E →L[ℝ] E, ‖A - 1‖ ≤ ε₀ →
            |√(LinearMap.BilinForm.detRatio (innerₗ S)
              (LinearMap.BilinForm.comp (innerₗ E) S.subtype (A.toLinearMap.comp S.subtype))) - 1| ≤
                C * ‖A - 1‖ := by
  refine ⟨1, r * 2 ^ (r - 1) + 1, one_pos, by positivity, fun E _ _ S _ hr A hA ↦ ?_⟩
  let B := LinearMap.toContinuousLinearMap (S.orthogonalCompression A.toLinearMap)
  have hB : ‖B - 1‖ ≤ ‖A - 1‖ := by
    have heval : B - 1 = S.orthogonalProjectionOnto ∘L (A - 1) ∘L S.subtypeL := by
      ext z : 1
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      simp [B, sub_apply, map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [heval]
    exact S.norm_orthogonalProjectionOnto_comp_comp_subtypeL_le S (A - 1)
  -- In an orthonormal basis of the plane, compare the matrix of the compression with `1`.
  let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hr)
  let M := LinearMap.toMatrix b.toBasis b.toBasis (B : S →ₗ[ℝ] S)
  have hone : LinearMap.toMatrix b.toBasis b.toBasis ((1 : S →L[ℝ] S) : S →ₗ[ℝ] S) = 1 := by
    rw [ContinuousLinearMap.toLinearMap_one, LinearMap.toMatrix_one]
  have hsub : ‖M - 1‖ ≤ ‖A - 1‖ := by
    rw [← hone, ← map_sub, ← ContinuousLinearMap.toLinearMap_sub, l2_opNorm_toMatrix]
    exact hB
  have hM : ‖M‖ ≤ 2 := by
    linarith [norm_le_norm_sub_add M 1, Matrix.l2_opNorm_one_le (n := Fin r) (𝕜 := ℝ)]
  have hdet : M.det = LinearMap.det (S.orthogonalCompression A.toLinearMap) := by
    simp only [M, B, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toMatrix]
  rw [S.detRatio_innerₗ_comp_eq_det_orthogonalCompression A.toLinearMap, ← hdet]
  have hpow : max ‖M‖ ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ^ (r - 1) ≤ 2 ^ (r - 1) :=
    pow_le_pow_left₀ (by positivity) (max_le hM (Matrix.l2_opNorm_one_le.trans one_le_two)) _
  have hbound := Matrix.norm_det_sub_le_l2_opNorm M 1
  rw [Matrix.det_one, Real.norm_eq_abs, Fintype.card_fin] at hbound
  calc |√M.det - 1| ≤ |M.det - 1| := Real.abs_sqrt_sub_one_le_abs_sub_one _
    _ ≤ r * max ‖M‖ ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ^ (r - 1) * ‖M - 1‖ := hbound
    _ ≤ (r * 2 ^ (r - 1) + 1) * ‖A - 1‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hpow r.cast_nonneg).trans
          (le_add_of_nonneg_right zero_le_one)

end TauCeti
