/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Smoothness
import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# The derivative of the curvature is bounded on compact sets

The covariant derivative `∇R` of the curvature of a smooth connection on a Riemannian vector
bundle, taken with a smooth connection on the tangent bundle, is a smooth tensor field. So on a
compact set it is bounded: `|(∇_v R)(u, w) s| ≤ C |v| |u| |w| |s|`. This is the analogue for `∇R` of
the bound on the curvature (`CovariantDerivative.exists_norm_curvatureTensor_le_of_isCompact`).

## Main results

* `CovariantDerivative.exists_norm_derivCurvatureTensor_le_of_isCompact`: the bound above.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On a compact set a continuous field of linear maps from the tangent spaces to the fibres of a
normed vector bundle is bounded. Stated for a general target bundle, so that instances on the
iterated homomorphism bundle of the curvature need not be searched for in the application. -/
private theorem exists_forall_norm_apply_le_of_isCompact [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {N : M → Type*} [TopologicalSpace (TotalSpace G N)]
    [∀ x, NormedAddCommGroup (N x)] [∀ x, NormedSpace ℝ (N x)] [FiberBundle G N]
    [VectorBundle ℝ G N] [ContinuousFiberNorm G N] {K : Set M} (hK : IsCompact K)
    {A : Π x : M, TangentSpace I x →L[ℝ] N x}
    (hA : Continuous fun x ↦ TotalSpace.mk' (E →L[ℝ] G)
      (E := fun y ↦ TangentSpace I y →L[ℝ] N y) x (A x)) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ u, ‖A x u‖ ≤ C * ‖u‖ :=
  let ⟨C, hC, h⟩ := hK.exists_forall_norm_section_le hA.continuousOn
  ⟨C, hC, fun x hx ↦ (A x).le_of_opNorm_le (h x hx)⟩

/-- **The covariant derivative of the curvature is bounded on compact sets**: for a smooth
connection on a Riemannian vector bundle and a compact set `K` there is a constant `C ≥ 0` with
`|(∇_v R)(u, w) s| ≤ C |v| |u| |w| |s|` at every point of `K`. -/
theorem exists_norm_derivCurvatureTensor_le_of_isCompact [T2Space M] [IsManifold I ∞ M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [IsContinuousRiemannianBundle F V]
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative covT ∞] {K : Set M} (hK : IsCompact K) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ (v u w : TangentSpace I x) (s : V x),
      ‖cov.derivCurvatureTensor covT x v u w s‖ ≤ C * ‖v‖ * ‖u‖ * ‖w‖ * ‖s‖ := by
  -- Cache the nested operator norms to bound instance search for the Hom-bundle evaluations.
  let _ : NormedAddCommGroup (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup (V x →L[ℝ] V x) := ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (V x →L[ℝ] V x) := ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedSpace
  let _ (x : M) : NormedAddCommGroup
    (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    ContinuousLinearMap.toNormedSpace
  obtain ⟨C, hC, h⟩ := exists_forall_norm_apply_le_of_isCompact (G := E →L[ℝ] E →L[ℝ] F →L[ℝ] F)
    (N := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x) hK
    (cov.contMDiff_derivCurvatureTensorCLM covT).continuous
  refine ⟨C, hC, fun x hx v u w s ↦ ?_⟩
  rw [← derivCurvatureTensorCLM_apply]
  exact (ContinuousLinearMap.le_opNorm _ s).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm₂ _ u w).trans (by gcongr; exact h x hx v)) (norm_nonneg s))

end CovariantDerivative
