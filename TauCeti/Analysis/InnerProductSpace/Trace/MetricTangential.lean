/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.Trace.NonsingularInverse
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Metric tangential traces near the Euclidean metric

The tangential trace of an ambient endomorphism `B` on a subspace `S`, computed with the metric
`⟪x, A y⟫`, contracts the compression of `A * B` with the inverse of the compressed metric
operator. In any basis of `S` it is the trace of the inverse of the matrix of `⟪x, A y⟫` times the
matrix of `⟪x, A (B y)⟫`. If `A` differs from the identity by `ε < 1` and `Γ` is an additive change
to the ambient endomorphism, the trace changes by at most
`dim S * ((1 - ε)⁻¹ * (2 * ε * ‖B‖ + (1 + ε) * ‖Γ‖))`, hence by at most
`dim S * (4 * ε * ‖B‖ + 3 * ‖Γ‖)` if `ε ≤ 1 / 2`.
-/

public noncomputable section

open ContinuousLinearMap Module TauCeti
open scoped InnerProductSpace

namespace Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (S : Submodule ℝ V)

/-- The tangential trace of `B` along `S` for the metric with Gram operator `A`. This contracts
`⟪x, A (B y)⟫` on `S` with the inverse of the restricted Gram operator. -/
def metricTangentialTrace [CompleteSpace S] (A B : V →L[ℝ] V) : ℝ :=
  LinearMap.trace ℝ S
    ((A.compression S.subtypeL).inverse * (A * B).compression S.subtypeL).toLinearMap

/-- The metric tangential trace is the trace of the compressed mixed operator contracted
with the inverse compressed Gram operator. -/
theorem metricTangentialTrace_def [CompleteSpace S] (A B : V →L[ℝ] V) :
    S.metricTangentialTrace A B =
      LinearMap.trace ℝ S
        ((A.compression S.subtypeL).inverse * (A * B).compression S.subtypeL).toLinearMap := by
  rw [metricTangentialTrace]

/-- The zero endomorphism has zero metric tangential trace. -/
@[simp]
theorem metricTangentialTrace_zero_right [CompleteSpace S] (A : V →L[ℝ] V) :
    S.metricTangentialTrace A 0 = 0 := by
  simp only [metricTangentialTrace_def, mul_zero, compression_zero, toLinearMap_zero, map_zero]

/-- The metric tangential trace is additive in the endomorphism. -/
theorem metricTangentialTrace_add_right [CompleteSpace S] (A B C : V →L[ℝ] V) :
    S.metricTangentialTrace A (B + C) =
      S.metricTangentialTrace A B + S.metricTangentialTrace A C := by
  simp only [metricTangentialTrace_def, mul_add, compression_add, toLinearMap_add, map_add]

/-- The metric tangential trace is homogeneous in the endomorphism. -/
theorem metricTangentialTrace_smul_right [CompleteSpace S] (A B : V →L[ℝ] V) (r : ℝ) :
    S.metricTangentialTrace A (r • B) = r * S.metricTangentialTrace A B := by
  simp only [metricTangentialTrace_def, mul_smul_comm, compression_smul, toLinearMap_smul,
    map_smul, smul_eq_mul]

/-- For the identity metric, the metric tangential trace is the trace of the compressed operator. -/
@[simp]
theorem metricTangentialTrace_one_left [CompleteSpace S] (B : V →L[ℝ] V) :
    S.metricTangentialTrace 1 B = LinearMap.trace ℝ S (B.compression S.subtypeL).toLinearMap := by
  rw [metricTangentialTrace_def, one_mul, S.compression_one_subtypeL]
  rw [inverse_one, one_mul]

/-- The change of tangential trace under a perturbation of the metric, at distance less than one
from the Euclidean metric in the operator norm, and of the ambient endomorphism. In infinite
dimension the traces and `finrank ℝ S` are `0`. -/
theorem abs_metricTangentialTrace_add_sub_trace_compression_le [CompleteSpace S]
    {A : V →L[ℝ] V} (B Γ : V →L[ℝ] V) (hA : ‖A - 1‖ < 1) :
    |S.metricTangentialTrace A (B + Γ) -
        LinearMap.trace ℝ S (B.compression S.subtypeL).toLinearMap| ≤
      (finrank ℝ S : ℝ) *
        ((1 - ‖A - 1‖)⁻¹ * (2 * ‖A - 1‖ * ‖B‖ + (1 + ‖A - 1‖) * ‖Γ‖)) := by
  by_cases hS : FiniteDimensional ℝ S
  swap
  · simp [metricTangentialTrace_def, TauCeti.LinearMap.trace_eq_zero_of_not_finite hS,
      finrank_of_not_finite hS]
  let L := A.compression S.subtypeL
  let Bₛ := B.compression S.subtypeL
  have hL : L.IsInvertible := S.isInvertible_compression_subtypeL_of_norm_sub_one_lt_one hA
  have hLinv : ‖L.inverse‖ ≤ (1 - ‖A - 1‖)⁻¹ :=
    S.norm_inverse_compression_subtypeL_le_of_norm_sub_one_lt_one hA
  have hleft : L.inverse * L = 1 := hL.inverse_comp_self
  have hE : ‖L - 1‖ ≤ ‖A - 1‖ := S.norm_compression_subtypeL_sub_one_le A
  have hB : ‖Bₛ‖ ≤ ‖B‖ := S.norm_compression_subtypeL_le B
  have hA' : ‖A‖ ≤ 1 + ‖A - 1‖ := by
    refine (norm_le_norm_add_norm_sub' A 1).trans (add_le_add ?_ le_rfl)
    simpa only [one_def] using (norm_id_le (𝕜 := ℝ) (E := V))
  let D := ((A - 1) * B).compression S.subtypeL - (L - 1) * Bₛ +
    (A * Γ).compression S.subtypeL
  have hD : D = (A * (B + Γ)).compression S.subtypeL - L * Bₛ := by
    dsimp only [D, Bₛ]
    rw [sub_mul, one_mul, compression_sub, sub_mul, one_mul, mul_add, compression_add]
    abel
  have hrewrite : L.inverse * (A * (B + Γ)).compression S.subtypeL - Bₛ = L.inverse * D := by
    rw [hD, mul_sub, ← mul_assoc, hleft, one_mul]
  have hDnorm : ‖D‖ ≤ 2 * ‖A - 1‖ * ‖B‖ + (1 + ‖A - 1‖) * ‖Γ‖ := by
    calc
      ‖D‖ ≤ ‖((A - 1) * B).compression S.subtypeL‖ + ‖(L - 1) * Bₛ‖ +
          ‖(A * Γ).compression S.subtypeL‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖A - 1‖ * ‖B‖ + ‖A - 1‖ * ‖B‖ + (1 + ‖A - 1‖) * ‖Γ‖ := by
        refine add_le_add (add_le_add ((S.norm_compression_subtypeL_le _).trans (norm_mul_le _ _))
          ((norm_mul_le _ _).trans (mul_le_mul hE hB (norm_nonneg _) (norm_nonneg _)))) ?_
        exact (S.norm_compression_subtypeL_le _).trans ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hA' (norm_nonneg _)))
      _ = _ := by ring
  rw [metricTangentialTrace_def, ← traceCLM_apply, ← traceCLM_apply, ← map_sub,
    ← Real.norm_eq_abs, hrewrite]
  exact (norm_traceCLM_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hLinv hDnorm (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hA.le))))
    (Nat.cast_nonneg _))

/-- For a metric at distance at most `1 / 2` from the Euclidean metric in the operator norm, the
tangential trace changes by at most `dim S * (4 * ‖A - 1‖ * ‖B‖ + 3 * ‖Γ‖)`. -/
theorem abs_metricTangentialTrace_add_sub_trace_compression_le_of_norm_sub_one_le_half
    [CompleteSpace S] {A : V →L[ℝ] V} (B Γ : V →L[ℝ] V) (hA : ‖A - 1‖ ≤ 1 / 2) :
    |S.metricTangentialTrace A (B + Γ) -
        LinearMap.trace ℝ S (B.compression S.subtypeL).toLinearMap| ≤
      (finrank ℝ S : ℝ) * (4 * ‖A - 1‖ * ‖B‖ + 3 * ‖Γ‖) := by
  have hA₁ : ‖A - 1‖ < 1 := hA.trans_lt one_half_lt_one
  have hinv : (1 - ‖A - 1‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (sub_pos.mpr hA₁)]
    linarith
  refine (S.abs_metricTangentialTrace_add_sub_trace_compression_le B Γ hA₁).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    _ ≤ 2 * (2 * ‖A - 1‖ * ‖B‖ + (3 / 2) * ‖Γ‖) := by
      gcongr
      linarith
    _ = _ := by ring

/-- In any basis of the plane, the metric tangential trace is the trace of the inverse of the matrix
of the metric `⟪x, A y⟫` times the matrix of the form `⟪x, A (B y)⟫`. The basis need not be
orthonormal, and the restricted metric need not be nondegenerate. -/
theorem metricTangentialTrace_eq_matrix_trace_inv_mul [CompleteSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ S) (A B : V →L[ℝ] V) :
    S.metricTangentialTrace A B =
      Matrix.trace ((Matrix.of fun i j ↦ ⟪(b i : V), A (b j : V)⟫_ℝ)⁻¹ *
        Matrix.of (fun i j ↦ ⟪(b i : V), A (B (b j : V))⟫_ℝ)) := by
  let : FiniteDimensional ℝ S := b.finiteDimensional_of_finite
  let G := Matrix.gram ℝ b
  -- The matrix of `⟪x, C y⟫` is the Gram matrix of `b` times the matrix of the compression of `C`.
  have hcomp (C : V →L[ℝ] V) : Matrix.of (fun i j ↦ ⟪(b i : V), C (b j : V)⟫_ℝ) =
      G * LinearMap.toMatrix b b (C.compression S.subtypeL).toLinearMap := by
    have h := LinearMap.gram_mul_toMatrix_toSesqForm_symm b
      (LinearMap.toSesqForm ℝ S S (C.compression S.subtypeL).toLinearMap)
    rw [LinearEquiv.symm_apply_apply] at h
    refine .trans ?_ h.symm
    ext i j
    rw [LinearMap.toMatrix₂_apply, LinearMap.toSesqForm_apply_apply]
    exact (inner_compression_apply C S.subtypeL (b i) (b j)).symm
  have hG : IsUnit G.det :=
    (Matrix.det_gram_ne_zero_iff_linearIndependent.2 b.linearIndependent).isUnit
  have hAB := hcomp (A * B)
  simp only [mul_apply_eq_comp] at hAB
  rw [hcomp A, hAB, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hG,
    metricTangentialTrace_def, toLinearMap_mul, toLinearMap_inverse,
    LinearMap.trace_ringInverse_mul_eq_matrix_trace b]

/-- In any basis orthonormal for the ambient metric restricted to the plane, the metric
tangential trace is the sum of the diagonal entries of `⟪x, A (B y)⟫`. -/
theorem metricTangentialTrace_eq_sum_inner_of_metric_orthonormal [CompleteSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ S)
    {A : V →L[ℝ] V} (B : V →L[ℝ] V)
    (hb : ∀ i j, ⟪(b i : V), A (b j : V)⟫_ℝ = if i = j then 1 else 0) :
    S.metricTangentialTrace A B = ∑ i, ⟪(b i : V), A (B (b i : V))⟫_ℝ := by
  have h1 : Matrix.of (fun i j ↦ ⟪(b i : V), A (b j : V)⟫_ℝ) = 1 :=
    Matrix.ext fun i j ↦ (hb i j).trans Matrix.one_apply.symm
  rw [S.metricTangentialTrace_eq_matrix_trace_inv_mul b, h1, inv_one, one_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.of_apply]

/-- Transporting the restricted metric to a finite-dimensional inner product space identifies
the compression trace with the intrinsic metric trace of the transported bilinear form. -/
theorem metricTangentialTrace_eq_metricTrace [CompleteSpace S] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (e : W ≃ₗ[ℝ] S) {A : V →L[ℝ] V} (B : V →L[ℝ] V)
    (he : ∀ x y, ⟪(e x : V), A (e y : V)⟫_ℝ = ⟪x, y⟫_ℝ) :
    S.metricTangentialTrace A B = LinearMap.BilinMap.metricTrace
      (LinearMap.BilinForm.comp (innerₗ V) (S.subtype.comp e.toLinearMap)
        (A.toLinearMap.comp (B.toLinearMap.comp (S.subtype.comp e.toLinearMap)))) := by
  let b := stdOrthonormalBasis ℝ W
  have hb (i k) : ⟪(b.toBasis.map e i : V), A (b.toBasis.map e k : V)⟫_ℝ =
      if i = k then 1 else 0 := by
    rw [Basis.map_apply, Basis.map_apply, he, b.coe_toBasis, b.inner_eq_ite]
  rw [S.metricTangentialTrace_eq_sum_inner_of_metric_orthonormal (b.toBasis.map e) B hb,
    LinearMap.BilinMap.metricTrace_eq_sum _ b]
  simp only [Basis.map_apply, b.coe_toBasis, LinearMap.BilinForm.comp_apply, LinearMap.comp_apply,
    innerₗ_apply_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe]

end Submodule
