/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# Curvature norm of a metric copy

The tautological isometry identifies the full curvature norm on the copy with that of the
supplied metric.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.WithMetric

/-- The full curvature norm on the metric copy equals that of the supplied metric. -/
@[simp]
theorem riemannCurvatureNorm_toWithMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (x : M) :
    (CovariantDerivative.leviCivitaConnection I (WithMetric g)).riemannCurvatureNorm
        (toWithMetric g x) = g.riemannCurvatureNorm x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [coe_riemannianIsometry, ofWithMetric_toWithMetric,
    ContMDiffRiemannianMetric.riemannCurvatureNorm_def] using
    ((riemannianIsometry g).isLocalRiemannianIsometry.riemannCurvatureNorm_map
      (toWithMetric g x)).symm

end TauCeti.WithMetric

namespace TauCeti.IsLocalRiemannianIsometry

open WithMetric

/-- A local Riemannian isometry between metric copies preserves the curvature norms of the
supplied metrics at the corresponding underlying points. -/
theorem riemannCurvatureNorm_withMetric
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {h : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
    {f : WithMetric g → WithMetric h} (hf : IsLocalRiemannianIsometry I J f)
    (x : WithMetric g) : h.riemannCurvatureNorm (f x).ofWithMetric =
      g.riemannCurvatureNorm x.ofWithMetric := by
  rw [← riemannCurvatureNorm_toWithMetric h, ← riemannCurvatureNorm_toWithMetric g]
  simpa only [toWithMetric_ofWithMetric] using hf.riemannCurvatureNorm_map x

end TauCeti.IsLocalRiemannianIsometry
