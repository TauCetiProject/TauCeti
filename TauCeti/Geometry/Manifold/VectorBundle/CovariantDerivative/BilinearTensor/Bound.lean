/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# Bounds for the covariant derivative of a field of bilinear forms

The covariant derivative `∇b` of a `C^1` field of bilinear forms `b` on a Riemannian vector bundle
is a continuous field of trilinear forms, for a smooth connection `∇`. So on a compact set
`|(∇_v b)(u, w)| ≤ C |u| |w| |v|` with one constant `C`. For the tangent bundle this bounds the
covariant derivative of a smooth two-form.

## Main results

* `CovariantDerivative.exists_abs_derivBilinearTensor_le_of_isCompact`: the bound on `∇b`.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContinuousRiemannianBundle F V]

/-- **The covariant derivative of a `C^1` field of bilinear forms is bounded on compact sets**: for
a smooth connection `∇` on a Riemannian vector bundle, a `C^1` field `b` of bilinear forms and a
compact set `K` there is a constant `C ≥ 0` with `|(∇_v b)(u, w)| ≤ C |u| |w| |v|` at every point of
`K`. -/
theorem exists_abs_derivBilinearTensor_le_of_isCompact (cov : _root_.CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] {b : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 1 (fun x ↦ TotalSpace.mk'
      (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (b x)))
    {K : Set M} (hK : IsCompact K) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ (u w : V x) (v : TangentSpace I x),
      |cov.derivBilinearTensor b x u w v| ≤ C * ‖u‖ * ‖w‖ * ‖v‖ := by
  -- Cache the nested operator norms to bound instance search for the Hom-bundle evaluations.
  let _ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup (V x →L[ℝ] V x →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (V x →L[ℝ] V x →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have : ContMDiffVectorBundle (∞ + 1) (F →L[ℝ] F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) I := .of_le (n := ∞) (by simp)
  have : ContMDiffCovariantDerivative cov.bilinear 0 :=
    ContMDiffCovariantDerivative.of_le (n := ∞) inferInstance bot_le
  obtain ⟨C, hC, h⟩ := hK.exists_forall_norm_section_le (F := E →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (E := fun x ↦ TangentSpace I x →L[ℝ] V x →L[ℝ] V x →L[ℝ] ℝ)
    (cov.bilinear.contMDiff_covariantDerivative (n := 0)
      (by simpa using hb)).continuous.continuousOn
  refine ⟨C, hC, fun x hx u w v ↦ ?_⟩
  rw [← cov.bilinear_apply (hb.mdifferentiableAt (by simp)), ← Real.norm_eq_abs]
  calc ‖cov.bilinear b x v u w‖ ≤ ‖cov.bilinear b x v‖ * ‖u‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm₂ _ u w
    _ ≤ (C * ‖v‖) * ‖u‖ * ‖w‖ := by
        gcongr
        exact (cov.bilinear b x).le_of_opNorm_le (h x hx) v
    _ = C * ‖u‖ * ‖w‖ * ‖v‖ := by ring

end CovariantDerivative
