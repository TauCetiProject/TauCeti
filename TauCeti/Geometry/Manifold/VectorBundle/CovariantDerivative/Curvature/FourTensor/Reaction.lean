/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.SlotAction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic

/-!
# The traced curvature action on the curvature four-tensor

Taking the trace of the curvature action on the four slots of the curvature tensor, then
antisymmetrizing in the two free curvature directions, gives two Ricci contractions
and the negative of Hamilton's quadratic reaction tensor.

## References

* P. Topping, *Lectures on the Ricci Flow*, Cambridge University Press (2006), Section 2.4,
  equation (2.4.2) and the ensuing antisymmetrization.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public noncomputable section

open Bundle TauCeti
open scoped ContDiff InnerProductSpace Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- The raised algebraic curvature tensor agrees with the tangent curvature operator. -/
theorem raisedCurvature_curvatureFourTensor (x : M) (a b : TangentSpace I x) :
    (cov.curvatureFourTensor x).raisedCurvature a b = cov.curvatureTensor x a b := by
  ext w
  apply ext_inner_right ℝ
  intro z
  rw [FourTensor.inner_raisedCurvature_left, curvatureFourTensor_apply]

variable [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- The antisymmetrized trace of the curvature action on the curvature four-tensor is
its first two Ricci slot terms minus the quadratic reaction. -/
theorem IsMetricCompatible.sum_curvatureFourTensor_endomorphismSlotSum_sub
    (hcov : IsMetricCompatible (V := (TangentSpace I : M → Type _)) cov)
    (ht : cov.torsion = 0) (x : M) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v z w : TangentSpace I x) :
    let r := cov.curvatureFourTensor x
    (∑ i, (r.endomorphismSlotSum (cov.curvatureTensor x u (e i)).toContinuousLinearMap
      ![e i, v, z, w] - r.endomorphismSlotSum (cov.curvatureTensor x v (e i)).toContinuousLinearMap
      ![e i, u, z, w])) =
      (∑ j, (cov.ricciTensor x u (e j) * r ![e j, v, z, w] +
        cov.ricciTensor x v (e j) * r ![u, e j, z, w])) -
      FourTensor.reactionTensor r ![u, v, z, w] := by
  simpa only [raisedCurvature_curvatureFourTensor, ricci_curvatureFourTensor] using
    FourTensor.IsAlgebraicCurvature.sum_endomorphismSlotSum_raisedCurvature_sub
      (cov.curvatureFourTensor x) (hcov.isAlgebraicCurvature_curvatureFourTensor cov ht x) e u v z w

end CovariantDerivative
