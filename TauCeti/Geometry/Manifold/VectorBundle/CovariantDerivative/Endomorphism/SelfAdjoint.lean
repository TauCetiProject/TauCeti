/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Covariant derivatives of symmetric endomorphisms

The second covariant derivative of a symmetric endomorphism is symmetric for any tangent
connection when the bundle connection is metric-compatible. The proof uses
`CovariantDerivative.IsMetricCompatible.inner_hom_eq` for the first derivatives.

Adapted from Otis Chodosh's Simons formalization in
ColdingMinicozziTheory at commit `201b2155b739`.
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/201b2155b739
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  (cov : CovariantDerivative I F V)
  {A : Π y : M, V y →L[ℝ] V y}

/-- Each second covariant derivative of a symmetric endomorphism is symmetric for a
metric-compatible bundle connection and any tangent connection. -/
theorem isSymmetric_secondCovariantDerivative_of_isSymmetric
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)))
    (hs : ∀ y, (A y).toLinearMap.IsSymmetric) (x : M) (u v : TangentSpace I x) :
    ((cov.hom cov).secondCovariantDerivative covT A x u v).toLinearMap.IsSymmetric := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hB := (cov.hom cov).contMDiff_apply hY hA
  have hAs (y : M) (w : TangentSpace I y) : (cov.hom cov A y w).toLinearMap.IsSymmetric :=
    fun a b ↦ hcov.inner_hom_eq (hA.mdifferentiable (by simp) y)
      (.of_forall fun z ↦ (hs z).apply_clm) w a b
  rw [secondCovariantDerivative_apply (cov.hom cov) covT hA x hY,
    ContinuousLinearMap.toLinearMap_sub]
  refine LinearMap.IsSymmetric.sub (fun a b ↦ ?_) (hAs x (covT Y x u))
  exact hcov.inner_hom_eq (hB.mdifferentiable (by simp) x)
    (.of_forall fun y ↦ (hAs y (Y y)).apply_clm) u a b

end CovariantDerivative
