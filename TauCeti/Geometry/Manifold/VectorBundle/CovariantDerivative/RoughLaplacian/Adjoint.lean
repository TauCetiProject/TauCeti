/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Fibrewise adjoints and the rough Laplacian

For a metric connection, the induced connection on endomorphisms preserves fibrewise
adjointness. Consequently, the second covariant derivative and its metric trace preserve
adjointness as well.
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace CovariantDerivative.IsMetricCompatible

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {A B : Π x : M, V x →L[ℝ] V x}

/-- If two endomorphism sections are adjoint near `x`, their second covariant
derivatives under a metric connection are adjoint at `x` in any two directions. -/
theorem inner_secondCovariantDerivative_hom_eq_inner
    (hcov : cov.IsMetricCompatible)
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hA : CMDiff ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)))
    (hB : CMDiff ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (B y)))
    {x : M} (hAB : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪A y u, v⟫ = ⟪u, B y v⟫)
    (a b : TangentSpace I x) (u v : V x) :
    ⟪(cov.hom cov).secondCovariantDerivative covT A x a b u, v⟫ =
      ⟪u, (cov.hom cov).secondCovariantDerivative covT B x a b v⟫ := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  have hA' := (cov.hom cov).contMDiff_apply hY hA
  have hB' := (cov.hom cov).contMDiff_apply hY hB
  have hAB' : ∀ᶠ y in 𝓝 x, ∀ p q : V y,
      ⟪cov.hom cov A y (Y y) p, q⟫ = ⟪p, cov.hom cov B y (Y y) q⟫ :=
    hAB.eventually_nhds.mono fun y hy p q ↦
      hcov.inner_hom_eq_inner_hom ((hA y).mdifferentiableAt (by simp))
        ((hB y).mdifferentiableAt (by simp)) hy (Y y) p q
  rw [secondCovariantDerivative_apply _ covT hA x hY a,
    secondCovariantDerivative_apply _ covT hB x hY a]
  simp only [sub_apply, inner_sub_left, inner_sub_right]
  rw [hcov.inner_hom_eq_inner_hom ((hA' x).mdifferentiableAt (by simp))
    ((hB' x).mdifferentiableAt (by simp)) hAB' a u v,
    hcov.inner_hom_eq_inner_hom ((hA x).mdifferentiableAt (by simp))
      ((hB x).mdifferentiableAt (by simp)) hAB (covT Y x a) u v]

/-- If two endomorphism sections are adjoint near `x`, their rough Laplacians are
adjoint at `x` for a metric bundle connection and any tangent connection. -/
theorem inner_roughLaplacian_hom_eq_inner
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hcov : cov.IsMetricCompatible)
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hA : CMDiff ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)))
    (hB : CMDiff ∞ (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (B y)))
    {x : M} (hAB : ∀ᶠ y in 𝓝 x, ∀ u v, ⟪A y u, v⟫ = ⟪u, B y v⟫)
    (u v : V x) :
    ⟪(cov.hom cov).roughLaplacian covT A x u, v⟫ =
      ⟪u, (cov.hom cov).roughLaplacian covT B x v⟫ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [roughLaplacian_eq_sum _ covT A x b, roughLaplacian_eq_sum _ covT B x b]
  simp only [neg_apply, sum_apply, inner_neg_left, inner_neg_right, sum_inner, inner_sum,
    hcov.inner_secondCovariantDerivative_hom_eq_inner covT hA hB hAB]

end CovariantDerivative.IsMetricCompatible
