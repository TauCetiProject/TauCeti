/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.AncientKappa.Basic
public import TauCeti.Geometry.RicciFlow.Einstein
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.RicciFlow.Noncollapsing.Einstein

/-!
# Ancient κ-solutions from compact Einstein metrics

On a compact connected manifold without boundary, a positive Einstein metric in positive
dimension with nonnegative curvature operator gives a shrinking flow. One positive finite
noncollapse constant works for its restriction to every regular terminal time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle CovariantDerivative Manifold Module Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A compact positive Einstein metric with nonnegative curvature operator gives an ancient
κ-solution, with the same noncollapse constant for all regular terminal times. -/
theorem exists_isAncientKappaSolution_einsteinFlow_of_ricciTensor_eq_smul_inner
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {c : ℝ}
    (hRic : ∀ x : M, letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x = c • innerₗ (TangentSpace I x))
    (hc : 0 < c) (hd : 0 < finrank ℝ E) (hop : ∀ x, g.HasNonnegativeCurvatureOperatorAt x) :
    ∃ κ, ∀ T : ℝ, 2 * c * T < 1 → TauCeti.IsAncientKappaSolution (g.einsteinFlow c) T κ := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  obtain ⟨κ, hκ, hκtop, hcollapse⟩ :=
    exists_pos_isKappaNoncollapsedOn_einsteinFlow_of_ricciTensor_eq_smul_inner
      (c := c) hRic hc.ne' hd
  refine ⟨κ, fun T hT ↦ ?_⟩
  have htime (t : ℝ) (ht : t ≤ T) : 2 * c * t < 1 :=
    (mul_le_mul_of_nonneg_left ht (mul_nonneg two_pos.le hc.le)).trans_lt hT
  obtain ⟨C, -, hC⟩ := g.exists_pos_riemannCurvatureNorm_einsteinFlow_le hc.le hT
  refine
    { isRicciFlowOn := (isRicciFlowOn_einsteinFlow hRic).mono fun t ht ↦ htime t ht
      connectedSpace := inferInstance
      boundaryless := inferInstance
      completeSpace := ?_
      curvatureOperator_nonneg t ht x :=
        hasNonnegativeCurvatureOperatorAt_einsteinFlow (hop x) (htime t ht)
      scalarCurvature_pos := ?_
      exists_riemannCurvatureNorm_le _ _ hb := ⟨C, fun t ht ↦ hC t (ht.2.trans hb)⟩
      kappa_pos := hκ
      kappa_lt_top := hκtop
      isKappaNoncollapsedOn := hcollapse.mono_domain fun t ht ↦ htime t ht }
  · intro t _
    let : EMetricSpace (WithMetric (g.einsteinFlow c t)) := .ofRiemannianMetric I _
    infer_instance
  · intro t ht x
    rw [scalarCurvature_einsteinFlow_of_ricciTensor_eq_smul_inner (htime t ht) (hRic x)]
    exact div_pos (mul_pos hd' hc) (sub_pos.2 (htime t ht))

/-- The shrinking Einstein flow of a compact connected metric of constant positive curvature
in dimension at least two is an ancient κ-solution with one constant `κ` for all regular
terminal times. -/
theorem exists_isAncientKappaSolution_einsteinFlow_of_isConstantCurvatureTensor
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {k : ℝ}
    (hk : g.IsConstantCurvatureTensor k) (hk₀ : 0 < k) (hd : 2 ≤ finrank ℝ E) :
    ∃ κ, ∀ T : ℝ, 2 * (((finrank ℝ E : ℝ) - 1) * k) * T < 1 →
      TauCeti.IsAncientKappaSolution (g.einsteinFlow (((finrank ℝ E : ℝ) - 1) * k)) T κ := by
  let c : ℝ := ((finrank ℝ E : ℝ) - 1) * k
  have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hc : 0 < c := mul_pos (by linarith) hk₀
  exact exists_isAncientKappaSolution_einsteinFlow_of_ricciTensor_eq_smul_inner
    hk.ricciTensor_eq_smul_inner hc (by omega)
    (hasNonnegativeCurvatureOperatorAt_of_isConstantCurvatureTensor hk hk₀.le)

end Bundle.ContMDiffRiemannianMetric
