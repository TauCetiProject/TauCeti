/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.TraceSquare
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Adjoint

/-!
# The rough Laplacian of raised Ricci curvature

Raising a Ricci index gives a smooth endomorphism field, and its trace is scalar curvature.
Consequently, the trace of its rough Laplacian is minus the scalar Laplacian.
For a metric-compatible torsion-free connection, the rough Laplacian is fibrewise
self-adjoint.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M
local notation "∇" => leviCivitaConnection I M
local notation "A" => cov.ricciEndomorphism g

/-- The trace of the raised Ricci tensor is scalar curvature. -/
@[simp]
theorem trace_ricciEndomorphism_ofRiemannianBundle (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (A x).toLinearMap = cov.scalarCurvature x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b, cov.scalarCurvature_eq_sum x b]
  simp only [ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, cov.inner_ricciEndomorphism_ofRiemannianBundle]

/-- The trace of the rough Laplacian of raised Ricci equals minus the scalar Laplacian. -/
theorem trace_roughLaplacian_ricciEndomorphism (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (((cov.hom cov).roughLaplacian ∇ A x).toLinearMap) =
      -laplaceBeltrami I cov.scalarCurvature x := by
  have h := cov.laplaceBeltrami_trace_endomorphism
    cov.contMDiff_ricciEndomorphism_ofRiemannianBundle x
  simp only [cov.trace_ricciEndomorphism_ofRiemannianBundle] at h
  linarith

/-- The rough Laplacian of raised Ricci curvature is fibrewise self-adjoint when the
connection inducing the endomorphism connection is metric-compatible and torsion-free. -/
theorem IsMetricCompatible.inner_roughLaplacian_ricciEndomorphism_eq_inner
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    ⟪(cov.hom cov).roughLaplacian covT (cov.ricciEndomorphism g) x u, v⟫_ℝ =
      ⟪u, (cov.hom cov).roughLaplacian covT (cov.ricciEndomorphism g) x v⟫_ℝ :=
  hcov.inner_roughLaplacian_hom_eq_inner covT cov.contMDiff_ricciEndomorphism_ofRiemannianBundle
    cov.contMDiff_ricciEndomorphism_ofRiemannianBundle
      (.of_forall (hcov.inner_ricciEndomorphism_eq_inner ht)) u v

end CovariantDerivative
