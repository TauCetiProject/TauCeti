/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import TauCeti.LinearAlgebra.BilinearForm.DetRatio
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Compression
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Metric tangential area density

The area factor of the metric `⟪x, A y⟫` on a finite-dimensional subspace is the square root of
the ratio of the Gram determinants of the restricted metric and the Euclidean metric. For
planes of a fixed dimension, this factor differs from one by at most a constant times
`‖A - 1‖` near the identity. The neighborhood and constant depend only on the plane dimension.
-/

public noncomputable section

open ContinuousLinearMap Module
open scoped InnerProductSpace

namespace TauCeti

/-- For planes of a fixed dimension, the tangential metric area density differs from one by
at most a constant times the operator-norm distance of the metric from the identity. The
neighborhood of the identity and the constant depend only on the plane dimension. -/
theorem exists_pos_abs_sqrt_detRatio_sub_one_le (r : ℕ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (S : Submodule ℝ E) [FiniteDimensional ℝ S], finrank ℝ S = r →
          ∀ A : E →L[ℝ] E, ‖A - 1‖ ≤ ε₀ →
            |√(LinearMap.BilinForm.detRatio (innerₗ S)
              (LinearMap.BilinForm.comp (innerₗ E) S.subtype (A.toLinearMap.comp S.subtype))) - 1| ≤
                C * ‖A - 1‖ := by
  obtain ⟨ε₀, C, hε₀, hC, hbound⟩ := exists_pos_abs_sqrt_det_sub_one_le (EuclideanSpace ℝ (Fin r))
  refine ⟨ε₀, C, hε₀, hC, fun E _ _ _ S _ hr A hA ↦ ?_⟩
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((stdOrthonormalBasis ℝ S).reindex (finCongr hr)).repr
  let X := S.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let L := A.compression X.toContinuousLinearMap
  have hL : ‖L - 1‖ ≤ ‖A - 1‖ := by
    dsimp only [L]
    rw [← compression_one X, ← compression_sub, compression_def]
    calc
      _ ≤ ‖X.toContinuousLinearMap‖ * ‖A - 1‖ * ‖X.toContinuousLinearMap‖ :=
        norm_adjoint_comp_comp_le _ _ _
      _ ≤ 1 * ‖A - 1‖ * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right X.norm_toContinuousLinearMap_le (norm_nonneg _))
        X.norm_toContinuousLinearMap_le (norm_nonneg _) (by simp)
      _ = _ := by simp
  have hX : X.toContinuousLinearMap = S.subtypeL ∘L
      (e.toContinuousLinearEquiv.symm : EuclideanSpace ℝ (Fin r) →L[ℝ] S) := by
    ext v
    simp [X, ← LinearIsometryEquiv.toContinuousLinearEquiv_symm]
  have hdet : L.det = (A.compression S.subtypeL).det := by
    have hAdj : adjoint (e.toContinuousLinearEquiv.symm : EuclideanSpace ℝ (Fin r) →L[ℝ] S) =
        (e.toContinuousLinearEquiv : S →L[ℝ] EuclideanSpace ℝ (Fin r)) := by
      ext v
      simp
    dsimp only [L]
    rw [hX, compression_comp, compression_def, hAdj, det_conj]
  have hratio : LinearMap.BilinForm.detRatio (innerₗ S)
      (LinearMap.BilinForm.comp (innerₗ E) S.subtype (A.toLinearMap.comp S.subtype)) =
      (A.compression S.subtypeL).det := by
    let b := stdOrthonormalBasis ℝ S
    have hb : LinearMap.BilinForm.toMatrix b.toBasis (innerₗ S) = 1 := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, b.inner_eq_ite, Matrix.one_apply]
    rw [b.toBasis.bilinFormDetRatio_eq_det_bilinFormToMatrix_of_eq_one hb,
      ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply,
      LinearMap.comp_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
      b.repr_apply_apply, coe_coe, inner_compression_apply, Submodule.subtype_apply,
      Submodule.subtypeL_apply, innerₗ_apply_apply]
  have h := hbound L (hL.trans hA)
  rw [hdet, ← hratio] at h
  exact h.trans (mul_le_mul_of_nonneg_left hL hC.le)

end TauCeti
