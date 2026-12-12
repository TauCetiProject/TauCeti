/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Flow

/-!
# Pullback along an integral flow

On the domain of a smooth flow, the derivative of a pulled-back metric pairing equals the
pullback of the metric Lie derivative. The two pushed-forward tangent vectors solve the
variational equation for integral curves, and metric compatibility gives the product rule.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- On the domain of a smooth flow, the derivative of the pulled-back metric pairing is the
pullback of the metric Lie derivative. -/
theorem hasDerivAt_inner_mfderiv_flowOf
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} {t : ℝ} (ht : (t, x) ∈ flowDomain X) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ g.inner (flowOf X s x)
        (mfderiv I I (flowOf X s) x u) (mfderiv I I (flowOf X s) x v))
      (g.lieDerivative X (flowOf X t x)
        (mfderiv I I (flowOf X t) x u) (mfderiv I I (flowOf X t) x v)) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let cov := leviCivitaConnection I M
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have hX := X.contMDiff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hΦ : ContMDiffAt (𝓘(ℝ).prod I) I 2 (Function.uncurry (flowOf X)) (t, x) :=
    contMDiffAt_flowOf_comp (by norm_num) hX contMDiffAt_fst contMDiffAt_snd ht
  have hγ := hΦ.curry_left.mdifferentiableAt (by norm_num)
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (flowOf X t x)
  have hu := differentiableAt_sectionCoord_mfderiv_family hΦ
    BoundarylessManifold.isInteriorPoint u _ hbase
  have hv := differentiableAt_sectionCoord_mfderiv_family hΦ
    BoundarylessManifold.isInteriorPoint v _ hbase
  have hcovu := alongCurve_mfderiv_flowOf cov htor hX ht u
  have hcovv := alongCurve_mfderiv_flowOf cov htor hX ht v
  have hd := (isMetricCompatible_leviCivitaConnection (M := M) I)
    |>.hasDerivAt_inner_alongCurve hγ hu hv
  rw [lieDerivative_apply]
  rw [hcovu, hcovv] at hd
  exact hd

end Bundle.ContMDiffRiemannianMetric
