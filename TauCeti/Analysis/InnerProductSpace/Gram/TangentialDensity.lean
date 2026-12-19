/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import TauCeti.Analysis.InnerProductSpace.Gram.Compression
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Metric tangential area density

The area factor of the metric `⟪x, A y⟫` on a finite-dimensional subspace is the square root of
the ratio of the Gram determinants of the restricted metric and the Euclidean metric. For
planes of a fixed dimension, this factor differs from one by at most a constant times
`‖A - 1‖` near the identity. The neighborhood and constant depend only on the plane dimension.
-/

public noncomputable section

open ContinuousLinearMap Module
open scoped InnerProductSpace Topology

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
  let F := EuclideanSpace ℝ (Fin r)
  have hdet₁ : (1 : F →L[ℝ] F).det = 1 := by
    rw [one_def, ContinuousLinearMap.det, coe_id, LinearMap.det_id]
  have hdiff : ContDiffAt ℝ 1 (fun L : F →L[ℝ] F ↦ √L.det) 1 :=
    (Real.contDiffAt_sqrt (hdet₁.trans_ne one_ne_zero)).comp _ contDiff_det.contDiffAt
  obtain ⟨C, hC, hbig⟩ := (hdiff.differentiableAt one_ne_zero).isBigO_sub.exists_pos
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp (Asymptotics.isBigOWith_iff.mp hbig)
  refine ⟨ρ / 2, C, half_pos hρ, hC, fun E _ _ _ S _ hr A hA ↦ ?_⟩
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((stdOrthonormalBasis ℝ S).reindex (finCongr hr)).repr
  let X := S.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let L := A.compression X.toContinuousLinearMap
  have hL : ‖L - 1‖ ≤ ‖A - 1‖ := by
    dsimp only [L]
    rw [← compression_one X, ← compression_sub]
    exact norm_compression_le (A - 1) X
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
  have hdist : dist L 1 < ρ := by
    rw [dist_eq_norm]
    exact (hL.trans hA).trans_lt (half_lt_self hρ)
  have h : |√L.det - 1| ≤ C * ‖L - 1‖ := by
    simpa only [hdet₁, Real.sqrt_one, Real.norm_eq_abs] using hbound hdist
  rw [hdet, ← A.detRatio_innerₗ_comp_eq_det_compression S] at h
  exact h.trans (mul_le_mul_of_nonneg_left hL hC.le)

end TauCeti
