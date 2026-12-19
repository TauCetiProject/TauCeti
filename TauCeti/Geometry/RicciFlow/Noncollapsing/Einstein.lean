/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Einstein
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Homothetic

/-!
# Noncollapse for constant-curvature Einstein families

On a compact manifold of dimension at least two, nonzero constant sectional curvature gives
a positive uniform lower bound for the reference curvature norm. The positive-scale Einstein
family therefore satisfies all-scale noncollapse on its entire regular time interval.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 8–9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Module
open scoped ContDiff ENNReal Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The Einstein family of a compact reference metric with nonzero constant sectional
curvature has one noncollapse constant at all scales on its regular time interval. -/
theorem exists_pos_isKappaNoncollapsedOn_einsteinFlow_of_isConstantCurvatureTensor
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {c k : ℝ}
    (hk : g.IsConstantCurvatureTensor k) (hk₀ : k ≠ 0) (hd : 2 ≤ finrank ℝ E) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧
      TauCeti.Manifold.IsKappaNoncollapsedOn (g.einsteinFlow c) {t | 2 * c * t < 1} κ ⊤ :=
  g.exists_pos_isKappaNoncollapsedOn_of_rescale_const (a := fun t ↦ 1 - 2 * c * t)
    (fun _ ht ↦ sub_pos.2 ht) (fun _ ht ↦ einsteinFlow_of_lt (g₀ := g) ht) (abs_pos.2 hk₀)
    (abs_le_riemannCurvatureNorm_of_isConstantCurvatureTensor hk hd)

end Bundle.ContMDiffRiemannianMetric
