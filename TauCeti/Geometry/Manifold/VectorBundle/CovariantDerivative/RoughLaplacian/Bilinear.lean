/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Bilinear

/-!
# Rough Laplacian on covariant bilinear tensors

For a smooth Levi-Civita connection of a fixed metric agreeing with the installed inner product,
subtracting a multiple of the metric adds the scalar Laplacian of the coefficient times the metric.

## References

* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) ∞}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The topology on the tangent dual makes addition continuous. -/
local instance (y : M) : ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := inferInstance

/-- Subtracting `f • g` from a smooth bilinear field adds `(Δ f) • g` to its positive rough
Laplacian, because the metric is parallel. -/
theorem roughLaplacian_bilinear_sub_smul_metric
    (hcov : g.IsLeviCivitaConnection cov)
    (hg : ∀ y (u v : TangentSpace I y), g y u v = inner ℝ u v)
    {B : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (B y)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    cov.bilinear.roughLaplacian cov (B - f • fun y ↦ g y) x =
      cov.bilinear.roughLaplacian cov B x + laplaceBeltrami I f x • g x := by
  let : ∀ y : M, TopologicalSpace (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ ↦ inferInstance
  exact cov.bilinear.roughLaplacian_sub_smul_of_parallel cov
    ((g.isLeviCivitaConnection_iff_of_apply_eq_inner hg).mp hcov) hB g.contMDiff
    hcov.isMetricCompatible.bilinear_metric_eq_zero hf x

end TauCeti.Manifold.ContMDiffNondegenerateMetric
