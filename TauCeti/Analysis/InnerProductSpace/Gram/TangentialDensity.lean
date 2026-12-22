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
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (S : Submodule ℝ E) [FiniteDimensional ℝ S], finrank ℝ S = r →
          ∀ A : E →L[ℝ] E, ‖A - 1‖ ≤ ε₀ →
            |√(LinearMap.BilinForm.detRatio (innerₗ S)
              (LinearMap.BilinForm.comp (innerₗ E) S.subtype (A.toLinearMap.comp S.subtype))) - 1| ≤
                C * ‖A - 1‖ := by
  let F := EuclideanSpace ℝ (Fin r)
  have hdet₁ : (1 : F →L[ℝ] F).det = 1 := det_one
  have hdiff : ContDiffAt ℝ 1 (fun L : F →L[ℝ] F ↦ √L.det) 1 :=
    (Real.contDiffAt_sqrt (hdet₁.trans_ne one_ne_zero)).comp _ contDiff_det.contDiffAt
  obtain ⟨C, hC, hbig⟩ := (hdiff.differentiableAt one_ne_zero).isBigO_sub.exists_pos
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp (Asymptotics.isBigOWith_iff.mp hbig)
  refine ⟨ρ / 2, C, half_pos hρ, hC, fun E _ _ S _ hr A hA ↦ ?_⟩
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((stdOrthonormalBasis ℝ S).reindex (finCongr hr)).repr
  let B := LinearMap.toContinuousLinearMap (S.orthogonalCompression A.toLinearMap)
  let eL := e.toContinuousLinearEquiv
  let L := (eL : S →L[ℝ] F) ∘L B ∘L (eL.symm : F →L[ℝ] S)
  have hB : ‖B - 1‖ ≤ ‖A - 1‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    have heval : (B - 1) z = S.orthogonalProjectionOnto ((A - 1) (z : E)) := by
      simp [B, sub_apply, map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [heval]
    calc
      _ ≤ ‖S.orthogonalProjectionOnto‖ * ‖(A - 1) (z : E)‖ :=
        S.orthogonalProjectionOnto.le_opNorm _
      _ ≤ ‖(A - 1) (z : E)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) S.orthogonalProjectionOnto_norm_le
      _ ≤ ‖A - 1‖ * ‖z‖ := (A - 1).le_opNorm (z : E)
  have hL : ‖L - 1‖ ≤ ‖A - 1‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    have heval : (L - 1) z = e ((B - 1) (e.symm z)) := by
      simp [L, eL, sub_apply, map_sub, ← LinearIsometryEquiv.toContinuousLinearEquiv_symm]
    rw [heval, e.norm_map]
    exact ((B - 1).le_opNorm _).trans (by rw [e.symm.norm_map]; gcongr)
  have hdet : L.det = LinearMap.det (S.orthogonalCompression A.toLinearMap) := by
    exact det_conj B eL
  have hdist : dist L 1 < ρ := by
    rw [dist_eq_norm]
    exact (hL.trans hA).trans_lt (half_lt_self hρ)
  have h : |√L.det - 1| ≤ C * ‖L - 1‖ := by
    simpa only [hdet₁, Real.sqrt_one, Real.norm_eq_abs] using hbound hdist
  rw [hdet, ← S.detRatio_innerₗ_comp_eq_det_orthogonalCompression A.toLinearMap] at h
  exact h.trans (mul_le_mul_of_nonneg_left hL hC.le)

end TauCeti
