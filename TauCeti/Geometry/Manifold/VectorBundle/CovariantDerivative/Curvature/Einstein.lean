/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.ContractedBianchi

/-!
# Einstein's constancy theorem

Let `∇` be a smooth metric-compatible torsion-free connection on the tangent bundle of a
Riemannian manifold `M` of dimension `n`, such as its Levi-Civita connection, and suppose that its
Ricci tensor is pointwise proportional to the metric, `Ric = a g` for a function `a : M → ℝ`.
If `n ≠ 2`, then `da = 0`; hence `a` is constant when `M` is connected, and an Einstein metric in
dimension at least three has constant Einstein factor.

This is the positive-definite case of the constancy of the Einstein factor for nondegenerate metrics
of any signature, `IsMetricCompatible.hasMFDerivAt_zero_of_ricciTensor_eq_smul` and
`IsMetricCompatible.eq_of_ricciTensor_eq_smul` in the namespace
`TauCeti.Manifold.ContMDiffNondegenerateMetric`, which follows from the contracted Bianchi identity
`2 div Ric = d Scal`: for `Ric = a g` it reads `2 da = n da`. In dimension two every metric has
`Ric = K g` for its Gaussian curvature `K`, which need not be constant.

## Main results

* `CovariantDerivative.hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner`: if `Ric = a g` near a
  point `x` and `n ≠ 2`, then `a` is differentiable at `x` with `da = 0`.
* `CovariantDerivative.eq_of_ricciTensor_eq_smul_inner`: **Einstein's constancy theorem**; on a
  preconnected manifold of dimension other than two, `Ric = a g` forces `a` to be constant.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the contracted Bianchi identity and Einstein metrics).
-/

public section

open Bundle TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Einstein's constancy theorem**, local form. Let a metric-compatible torsion-free connection
have Ricci tensor `Ric = a g` near a point `x`, for a function `a`, in dimension other than two.
Then `a` is differentiable at `x` with derivative `0`. -/
theorem hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E ≠ 2) {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • innerₗ (TangentSpace I y)) :
    HasMFDerivAt I 𝓘(ℝ) a x 0 :=
  (isMetricCompatible_ofRiemannianBundle_iff.2 hcov).hasMFDerivAt_zero_of_ricciTensor_eq_smul
    (by simp) ht hdim <| ha.mono fun y hy ↦ by
      ext u v
      simp [hy]

/-- **Einstein's constancy theorem.** Let a metric-compatible torsion-free connection on a
preconnected manifold, of dimension other than two, have Ricci tensor `Ric = a g` for a function
`a`. Then `a` is constant. -/
theorem eq_of_ricciTensor_eq_smul_inner [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E ≠ 2)
    {a : M → ℝ} (ha : ∀ y, cov.ricciTensor y = a y • innerₗ (TangentSpace I y)) (x y : M) :
    a x = a y :=
  (isMetricCompatible_ofRiemannianBundle_iff.2 hcov).eq_of_ricciTensor_eq_smul
    (by simp) ht hdim (fun z ↦ by
      ext u v
      simp [ha z]) x y

end CovariantDerivative
