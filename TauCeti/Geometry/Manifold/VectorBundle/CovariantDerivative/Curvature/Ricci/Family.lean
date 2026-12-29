/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family

/-!
# Ricci curvature of a member of a smooth metric family

If a family member agrees with the installed Riemannian metric, their Ricci tensors agree.

## References

* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (g : ContMDiffNondegenerateMetricFamily I M IP P)

/-- The Ricci tensor of a family member equal to the installed metric is the Ricci tensor of
the installed Levi-Civita connection. -/
theorem ricciTensor_eq_ricciTensor_leviCivitaConnection_of_apply_eq_inner {p : P}
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (hD : (g.metric p).IsLeviCivitaConnection D)
    (hg : ∀ y (u v : TangentSpace I y), g (p, y) u v = inner ℝ u v) :
    D.ricciTensor = (CovariantDerivative.leviCivitaConnection I M).ricciTensor :=
  funext (hD.ricciTensor_eq_ricciTensor_leviCivitaConnection
    (g.metric_apply_eq_inner_of_apply_eq_inner hg))

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- A family member equal to a Riemannian metric has the scalar curvature of that metric. -/
theorem scalarCurvature_eq_of_metric_eq {p : P}
    {r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : g.metric p = r.toNondegenerateMetric) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
    (g.metric p).leviCivitaConnection.scalarCurvature x = r.scalarCurvature x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
  simp only [ContMDiffRiemannianMetric.scalarCurvature_def,
    CovariantDerivative.scalarCurvature_apply,
    g.ricciTensor_eq_ricciTensor_leviCivitaConnection_of_apply_eq_inner
      (g.metric p).isLeviCivitaConnection_leviCivitaConnection
      (g.apply_eq_inner_of_metric_eq hr)]

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
