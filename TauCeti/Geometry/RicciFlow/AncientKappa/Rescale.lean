/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.AncientKappa.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Rescale
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance

/-!
# Rescaling ancient κ-solutions

For an ancient κ-solution `g` ending at `T`, the parabolic rescaling
`t ↦ Q g (b + t / Q)` about `b ≤ T`, with `Q > 0`, is an ancient κ-solution
ending at zero with the same noncollapse constant.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set
open Bundle.ContMDiffRiemannianMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [LindelofSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T b : ℝ} {κ : ℝ≥0∞}

namespace IsAncientKappaSolution

/-- A positive parabolic rescaling about any ancient time gives an ancient κ-solution
ending at zero, with the same noncollapse constant. -/
theorem parabolicRescale (hg : IsAncientKappaSolution g T κ) (hb : b ≤ T)
    {Q : ℝ} (hQ : 0 < Q) : IsAncientKappaSolution (Manifold.parabolicRescale g b hQ) 0 κ := by
  have htime (t : ℝ) (ht : t ≤ 0) : b + t / Q ≤ T :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht hQ.le)).trans hb
  refine
    { isRicciFlowOn := (hg.mono_time hb).isRicciFlowOn.parabolicRescale_Iic_zero hQ
      connectedSpace := hg.connectedSpace
      boundaryless := hg.boundaryless
      completeSpace := ?_
      curvatureOperator_nonneg := ?_
      scalarCurvature_pos := ?_
      exists_riemannCurvatureNorm_le := ?_
      kappa_pos := hg.kappa_pos
      kappa_lt_top := hg.kappa_lt_top
      isKappaNoncollapsedOn := (hg.mono_time hb).isKappaNoncollapsedOn.parabolicRescale_top hQ }
  · intro t ht
    rw [Manifold.parabolicRescale_def]
    exact ((g (b + t / Q)).completeSpace_rescale_const_iff hQ).2
      (hg.completeSpace _ (htime t ht))
  · intro t ht x
    rw [Manifold.parabolicRescale_def]
    exact ((g (b + t / Q)).hasNonnegativeCurvatureOperatorAt_rescale_const_iff hQ x).2
      (hg.curvatureOperator_nonneg _ (htime t ht) x)
  · intro t ht x
    rw [Manifold.scalarCurvature_parabolicRescale]
    exact mul_pos (inv_pos.2 hQ) (hg.scalarCurvature_pos _ (htime t ht) x)
  · intro a d hd
    obtain ⟨C, hC⟩ := hg.exists_riemannCurvatureNorm_le (b + a / Q) (b + d / Q) (htime d hd)
    refine ⟨Q⁻¹ * C, fun t ht x ↦ ?_⟩
    rw [Manifold.riemannCurvatureNorm_parabolicRescale]
    refine mul_le_mul_of_nonneg_left (hC _ ⟨?_, ?_⟩ x) (inv_nonneg.2 hQ.le)
    · exact add_le_add_right (div_le_div_of_nonneg_right ht.1 hQ.le) b
    · exact add_le_add_right (div_le_div_of_nonneg_right ht.2 hQ.le) b

end IsAncientKappaSolution

end TauCeti
