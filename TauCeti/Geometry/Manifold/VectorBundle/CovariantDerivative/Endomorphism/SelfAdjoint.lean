/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import Mathlib.Tactic.Linarith

/-!
# Covariant derivatives of symmetric endomorphisms

The induced endomorphism connection of a metric-compatible connection preserves
`LinearMap.IsSymmetric`, as does its second covariant derivative for any tangent connection.

Adapted from Otis Chodosh's Simons formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/201b2155b739a56d9f8efce158d032a2ceeddde6).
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

/-- The induced endomorphism connection of a metric-compatible connection preserves symmetry. -/
theorem isSymmetric_hom_of_isSymmetric (hcov : cov.IsMetricCompatible)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)))
    (hs : ∀ y, (A y).toLinearMap.IsSymmetric) (x : M) (w : TangentSpace I x) :
    (cov.hom cov A x w).toLinearMap.IsSymmetric := by
  intro u v
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I F ∞ u
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I F ∞ v
  have hAU := (hA.clm_bundle_apply hU).mdifferentiable (by simp) x
  have hAW := (hA.clm_bundle_apply hW).mdifferentiable (by simp) x
  have heq : (fun y ↦ ⟪A y (U y), W y⟫_ℝ) =
      fun y ↦ ⟪U y, A y (W y)⟫_ℝ := funext fun y ↦ hs y _ _
  have hd := congrArg (fun g : M → ℝ ↦ mvfderiv I g x w) heq
  have hd₁ := hcov.mvfderiv_inner_eq
    (extend E w) hAU (hW.mdifferentiable (by simp) x)
  have hd₂ := hcov.mvfderiv_inner_eq
    (extend E w) (hU.mdifferentiable (by simp) x) hAW
  simp only [extend_apply_self] at hd₁ hd₂
  rw [hd₁, hd₂] at hd
  simp only [ContinuousLinearMap.coe_coe]
  rw [hom_apply cov cov (hA.mdifferentiable (by simp) x)
      (hU.mdifferentiable (by simp) x),
    hom_apply cov cov (hA.mdifferentiable (by simp) x)
      (hW.mdifferentiable (by simp) x), inner_sub_left, inner_sub_right]
  have h₁ := (hs x).apply_clm (cov U x w) (W x)
  have h₂ := (hs x).apply_clm (U x) (cov W x w)
  linarith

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
  have hsB : ∀ y, (cov.hom cov A y (Y y)).toLinearMap.IsSymmetric :=
    fun y ↦ cov.isSymmetric_hom_of_isSymmetric hcov hA hs y (Y y)
  rw [secondCovariantDerivative_apply (cov.hom cov) covT hA x hY,
    ContinuousLinearMap.toLinearMap_sub]
  exact (cov.isSymmetric_hom_of_isSymmetric hcov hB hsB x u).sub
    (cov.isSymmetric_hom_of_isSymmetric hcov hA hs x (covT Y x u))

end CovariantDerivative
