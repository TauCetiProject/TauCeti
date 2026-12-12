/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.LinearAlgebra.BilinearForm.DetRatio
public import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Metric tangential area density

The area factor of the metric `⟪x, A y⟫` on a subspace is the square root of the determinant of
its compressed Gram operator. For planes of a fixed dimension, this factor differs from one
by at most a constant times `‖A - 1‖` near the identity. The constants are independent of the
ambient space and of the choice of plane. In finite dimension this is the square root of the
ratio of the Gram determinants of the restricted metric and the Euclidean metric.
-/

public noncomputable section

open ContinuousLinearMap Metric Module
open scoped InnerProductSpace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (S : Submodule ℝ E)

/-- The area density of the metric `⟪x, A y⟫` restricted to `S`, relative to Euclidean area. -/
def metricTangentialDensity [CompleteSpace S] (A : E →L[ℝ] E) : ℝ :=
  √((A.compression S.subtypeL).det)

/-- The tangential area density is nonnegative. -/
theorem metricTangentialDensity_nonneg [CompleteSpace S] (A : E →L[ℝ] E) :
    0 ≤ S.metricTangentialDensity A := Real.sqrt_nonneg _

/-- The Euclidean metric has tangential area density one. -/
@[simp]
theorem metricTangentialDensity_one [CompleteSpace S] : S.metricTangentialDensity 1 = 1 := by
  rw [metricTangentialDensity, ← S.subtypeₗᵢ_toContinuousLinearMap, compression_one]
  rw [show (1 : S →L[ℝ] S).det = 1 from det_id, Real.sqrt_one]

private theorem exists_pos_abs_sqrt_det_sub_one_le (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ L : F →L[ℝ] F, ‖L - 1‖ ≤ ε₀ →
      |√L.det - 1| ≤ C * ‖L - 1‖ := by
  have hdet₁ : (1 : F →L[ℝ] F).det = 1 := det_id
  have hdiff : ContDiffAt ℝ 1 (fun L : F →L[ℝ] F ↦ √L.det) 1 :=
    (Real.contDiffAt_sqrt (hdet₁.trans_ne one_ne_zero)).comp _ contDiff_det.contDiffAt
  obtain ⟨K, U, hU, hLip⟩ := hdiff.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ρ / 2, (K : ℝ) + 1, half_pos hρ, add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one,
    fun L hL ↦ ?_⟩
  have hLU : L ∈ U := hball (by
    simpa only [mem_ball, dist_eq_norm] using hL.trans_lt (half_lt_self hρ))
  have h1U : (1 : F →L[ℝ] F) ∈ U := hball (mem_ball_self hρ)
  have h : |√L.det - 1| ≤ (K : ℝ) * ‖L - 1‖ := by
    simpa only [dist_eq_norm, hdet₁, Real.sqrt_one, Real.norm_eq_abs] using
      hLip.dist_le_mul L hLU 1 h1U
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- For planes of a fixed dimension, the tangential metric area density differs from one by
at most a constant times the operator-norm distance of the metric from the identity. The
neighborhood of the identity and the constant depend only on the plane dimension. -/
theorem exists_pos_metricTangentialDensity_bound (r : ℕ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (S : Submodule ℝ E) [CompleteSpace S], finrank ℝ S = r →
          ∀ A : E →L[ℝ] E, ‖A - 1‖ ≤ ε₀ →
            |S.metricTangentialDensity A - 1| ≤ C * ‖A - 1‖ := by
  obtain ⟨ε₀, C, hε₀, hC, hbound⟩ := exists_pos_abs_sqrt_det_sub_one_le (EuclideanSpace ℝ (Fin r))
  refine ⟨ε₀, C, hε₀, hC, fun E _ _ _ S _ hr A hA ↦ ?_⟩
  by_cases hfin : FiniteDimensional ℝ S
  swap
  · simp only [metricTangentialDensity, ContinuousLinearMap.det,
      LinearMap.det_eq_one_of_not_module_finite hfin, Real.sqrt_one, sub_self, abs_zero]
    exact mul_nonneg hC.le (norm_nonneg _)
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
      (e.symm : EuclideanSpace ℝ (Fin r) →L[ℝ] S) := rfl
  have hdet : L.det = (A.compression S.subtypeL).det := by
    dsimp only [L]
    rw [hX, compression_comp, compression_def, e.symm.adjoint_eq_symm, e.symm_symm]
    exact det_conj _ e.toContinuousLinearEquiv
  have h := hbound L (hL.trans hA)
  rw [hdet] at h
  exact h.trans (mul_le_mul_of_nonneg_left hL hC.le)

/-- In a Euclidean orthonormal basis, the tangential metric area density is the square root
of the metric Gram determinant. -/
theorem metricTangentialDensity_eq_sqrt_det_gram [CompleteSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ S) (A : E →L[ℝ] E) :
    S.metricTangentialDensity A = √(Matrix.of fun i j ↦ ⟪(b i : E), A (b j : E)⟫_ℝ).det := by
  have hgram : LinearMap.toMatrix b.toBasis b.toBasis (A.compression S.subtypeL).toLinearMap =
      Matrix.of (fun i j ↦ ⟪(b i : E), A (b j : E)⟫_ℝ) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
      b.repr_apply_apply, coe_coe, inner_compression_apply]
    rfl
  rw [metricTangentialDensity, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, hgram]

/-- The area density is the square root of the Gram determinant ratio of the two bilinear
forms on the plane. -/
theorem metricTangentialDensity_eq_sqrt_detRatio [FiniteDimensional ℝ S] (A : E →L[ℝ] E) :
    S.metricTangentialDensity A = √(LinearMap.BilinForm.detRatio (innerₗ S)
      (LinearMap.BilinForm.comp (innerₗ E) S.subtype (A.toLinearMap.comp S.subtype))) := by
  let b := stdOrthonormalBasis ℝ S
  have hb : LinearMap.BilinForm.toMatrix b.toBasis (innerₗ S) = 1 := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, b.inner_eq_ite, Matrix.one_apply]
  rw [b.toBasis.bilinFormDetRatio_eq_det_bilinFormToMatrix_of_eq_one hb,
    S.metricTangentialDensity_eq_sqrt_det_gram b A]
  congr 2
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, b.coe_toBasis, LinearMap.BilinForm.comp_apply,
    LinearMap.comp_apply, Matrix.of_apply]
  rfl

end Submodule
