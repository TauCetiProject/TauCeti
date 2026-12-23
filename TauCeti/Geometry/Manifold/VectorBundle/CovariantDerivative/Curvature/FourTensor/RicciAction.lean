/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.SecondDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Reaction

/-!
# Ricci slot action in the lowered curvature identity

The fixed-input Ricci and second Ricci derivative terms combine with the rough Laplacian,
Hamilton's quadratic reaction and the Ricci action on the four curvature slots.

## References

* P. Topping, *Lectures on the Ricci Flow*, Cambridge University Press (2006), §2.5.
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
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

namespace IsLeviCivitaConnection

/-- The pointwise Ricci and second Ricci derivative expression in the lowered curvature
variation along `-2 Ric` equals the negative lowered rough Laplacian plus Hamilton's reaction,
with the four Ricci endomorphism slot terms subtracted. -/
theorem neg_two_mul_ricciTensor_curvatureTensor_sub_secondCovariantDerivativeRicciTensor_eq
    (hLC : cov.IsLeviCivitaConnection I) (x : M) (u v z w : TangentSpace I x) :
    let D := cov.secondCovariantDerivativeRicciTensor x
    let r := cov.curvatureFourTensor x
    let A := FourTensor.ricciEndomorphism r
    (-2 * cov.ricciTensor x (cov.curvatureTensor x u v w) z -
      D u v w z - D u w v z + D u z v w + D v u w z + D v w u z - D v z u w =
      -inner ℝ ((cov.hom (cov.hom (cov.hom cov))).roughLaplacian cov cov.curvatureTensorCLM
        x u v w) z + FourTensor.reactionTensor r ![u, v, z, w] -
        r.endomorphismSlotSum (LinearMap.toContinuousLinearMap A) ![u, v, z, w]) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let r := cov.curvatureFourTensor x
  let A := FourTensor.ricciEndomorphism r
  let K := cov.curvatureTensor x u v
  have hR := hLC.isMetricCompatible.sum_curvatureFourTensor_endomorphismSlotSum_sub
    hLC.torsion x e u v z w
  have hL := hLC.neg_inner_roughLaplacian_curvatureTensorCLM_eq x e u v z w
  have hC := cov.secondCovariantDerivativeRicciTensor_sub_swap x (congrFun hLC.torsion x) u v w z
  have hfirst := r.sum_ricci_mul_first e u v z w
  have hsecond := r.sum_ricci_mul_second e u v z w
  simp only [r, ricci_curvatureFourTensor] at hfirst hsecond
  have hthird : r ![u, v, A z, w] = cov.ricciTensor x (K w) z := by
    rw [curvatureFourTensor_apply, real_inner_comm (A z) (K w),
      FourTensor.inner_ricciEndomorphism_left, ricci_curvatureFourTensor]
    exact IsMetricCompatible.ricciTensor_comm (cov := cov) hLC.isMetricCompatible hLC.torsion x z
      (K w)
  have hfourth : r ![u, v, z, A w] = -cov.ricciTensor x w (K z) := by
    rw [curvatureFourTensor_apply, hLC.isMetricCompatible.inner_curvatureTensor_eq_neg x u v,
      FourTensor.inner_ricciEndomorphism_left, ricci_curvatureFourTensor]
  dsimp only at hL hR ⊢
  rw [FourTensor.endomorphismSlotSum_apply_vec]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Finset.sum_add_distrib, hfirst, hsecond] at hR
  -- Fold the fixed curvature and Ricci endomorphism so the slot identities rewrite.
  change _ = _ + _ - (r ![A u, v, z, w] + r ![u, A v, z, w] +
    r ![u, v, A z, w] + r ![u, v, z, A w])
  rw [hthird, hfourth]
  linarith only [hL, hR, hC]

end IsLeviCivitaConnection

end CovariantDerivative
