/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.SecondDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.LowerIndex

/-!
# Covariant derivatives of raised Ricci curvature

Metric compatibility allows raising a Ricci index before differentiating. Taking
the negative trace of the second derivative therefore agrees with the rough
Laplacian of the raised Ricci endomorphism.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Lowering the raised Ricci derivative gives the covariant derivative of Ricci. -/
theorem IsMetricCompatible.inner_hom_ricciEndomorphism_eq_derivRicciTensor
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (a u v : TangentSpace I x) :
    inner ℝ (cov.hom cov (cov.ricciEndomorphism
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)) x a u) v =
        cov.derivRicciTensor x u v a := by
  rw [cov.derivRicciTensor_def]
  exact hcov.inner_hom_eq_derivBilinearTensor
    (cov.contMDiff_ricciEndomorphism_ofRiemannianBundle.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall cov.inner_ricciEndomorphism_ofRiemannianBundle) a u v

namespace IsMetricCompatible

/-- Lowering a raised Ricci index commutes with the second covariant derivative. -/
theorem inner_secondCovariantDerivative_ricciEndomorphism_eq_secondCovariantDerivativeRicciTensor
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (a b u v : TangentSpace I x) :
    inner ℝ ((cov.hom cov).secondCovariantDerivative cov (cov.ricciEndomorphism
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)) x a b u) v =
      cov.secondCovariantDerivativeRicciTensor x a b u v := by
  rw [secondCovariantDerivativeRicciTensor_def]
  exact hcov.inner_secondCovariantDerivative_hom_eq_secondCovariantDerivative_bilinear cov
    cov.contMDiff_ricciEndomorphism_ofRiemannianBundle cov.contMDiff_ricciTensor
    cov.inner_ricciEndomorphism_ofRiemannianBundle x a b u v

end IsMetricCompatible

/-- The negative rough Laplacian of raised Ricci paired against a tangent vector gives the
metric trace of the second covariant derivative of Ricci. -/
theorem IsLeviCivitaConnection.neg_inner_roughLaplacian_ricciEndomorphism_eq_sum
    (hcov : CovariantDerivative.IsLeviCivitaConnection I cov)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    -inner ℝ ((cov.hom cov).roughLaplacian (leviCivitaConnection I M) (cov.ricciEndomorphism
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)) x u) v =
      ∑ i, cov.secondCovariantDerivativeRicciTensor x (b i) (b i) u v := by
  rw [← (cov.hom cov).roughLaplacian_eq_roughLaplacian_leviCivitaConnection cov hcov x,
    (cov.hom cov).roughLaplacian_eq_sum cov _ x b]
  simp only [neg_apply, inner_neg_left, neg_neg, sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact hcov.isMetricCompatible
    |>.inner_secondCovariantDerivative_ricciEndomorphism_eq_secondCovariantDerivativeRicciTensor
      x (b i) (b i) u v

end CovariantDerivative
