/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.SecondDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Reaction
public import TauCeti.Geometry.RicciFlow.CurvatureVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

/-!
# Evolution of the lowered Riemann tensor

The curvature of a Ricci flow evolves by the negative rough Laplacian, Hamilton's quadratic
reaction, and four terms from the Ricci action on fixed tangent inputs. The formula uses the
slot convention `Rm(u,v,z,w) = ⟪R(u,v)w,z⟫`.

## References

* P. Topping, *Lectures on the Ricci Flow*, Cambridge University Press (2006), §2.5.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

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
theorem
  eq_neg_inner_roughLaplacian_add_reactionTensor_sub_endomorphismSlotSum_ricciEndomorphism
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

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

open CovariantDerivative.IsLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, ContMDiffCovariantDerivative (cov s) ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- The metric-lowered Riemann curvature of a Ricci flow evolves by the negative rough
Laplacian, Hamilton's quadratic reaction, and one Ricci correction for each fixed input. -/
theorem hasDerivAt_metric_apply_curvatureTensor_of_ricciFlow
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) (u v z w : TangentSpace I x) :
    let c := cov t
    let r := c.curvatureFourTensor x
    let A := FourTensor.ricciEndomorphism r
    HasDerivAt (fun s ↦ g (s, x) ((cov s).curvatureTensor x u v w) z)
      (-inner ℝ ((c.hom (c.hom (c.hom c))).roughLaplacian c c.curvatureTensorCLM x u v w) z +
        FourTensor.reactionTensor r ![u, v, z, w] -
        r.endomorphismSlotSum (LinearMap.toContinuousLinearMap A) ![u, v, z, w]) t := by
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.metric t, (g.metric t).contMDiff, fun y u v ↦ by
      rw [ContMDiffNondegenerateMetric.toContMDiffSection_apply,
        g.metric_apply_eq_inner_of_apply_eq_inner hg]⟩
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  refine
    (g.hasDerivAt_metric_apply_curvatureTensor_secondCovariantDerivativeRicciTensor_of_ricciFlow
      hcov hg hflow x u v w z).congr_deriv ?_
  exact
    eq_neg_inner_roughLaplacian_add_reactionTensor_sub_endomorphismSlotSum_ricciEndomorphism
      hLC x u v z w

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
