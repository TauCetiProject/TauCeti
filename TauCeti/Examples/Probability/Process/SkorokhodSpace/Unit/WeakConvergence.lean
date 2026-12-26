/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction
import TauCeti.Examples.Probability.Process.SkorokhodSpace.Unit
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Probability.Process.SkorokhodSpace.Unit.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Unit.WeakConvergence

/-!
# Checks: convergence in law through restrictions to bounded intervals

These examples check `TauCeti.Cadlag.tendsto_iff_tendsto_map_restrictUnit` on point masses:

* a jump that escapes to infinity disappears in the limit: the point masses at `1_{[a, ∞)}` converge
  to that at the zero path as `a → ∞`, since their restrictions to `[0, t]` are zero for `a > t`;
* the restrictions may fail to converge at a fixed jump time of the limit: as `a ↑ 1`, the point
  masses at `1_{[0, a)}` converge to that at `1_{[0, 1)}`, but their restrictions to `[0, 1]` do
  not converge to that of the limit;
* the restrictions to a single interval do not suffice for the converse: the point masses at
  `1_{[2, ∞)}` and at the zero path have the same restriction to `[0, 1]`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §16, p. 167.
-/

open Filter MeasureTheory TauCeti.Cadlag TauCeti.Examples.SkorokhodFiniteDimensional
open TauCeti.Examples.SkorokhodUnit
open scoped NNReal Topology

public section

namespace TauCeti.Examples.SkorokhodUnitWeakConvergence

/-- If `t < a`, then the restrictions to `[0, t]` of `1_{[a, ∞)}` and of the zero path agree. -/
theorem restrictUnit_unitStep_of_lt {a t : ℝ≥0} (h : t < a) :
    restrictUnit t (unitStep a) = restrictUnit t (const 0) :=
  restrictUnit_congr fun s hs ↦ by simp [unitStep_apply, not_le.2 (hs.trans_lt h)]

-- The point masses at `1_{[a, ∞)}` converge to that at the zero path as `a → ∞`.
example : Tendsto (fun a ↦ diracProba (unitStep a)) atTop (𝓝 (diracProba (const (0 : ℝ)))) := by
  refine tendsto_iff_tendsto_map_restrictUnit.2 fun t _ _ ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop t] with a ha
  simp only [ProbabilityMeasure.map_diracProba (measurable_restrictUnit t),
    restrictUnit_unitStep_of_lt ha]

-- As `a ↑ 1`, the point masses at `1_{[0, a)}` converge to that at `1_{[0, 1)}`.
example : Tendsto (fun a ↦ diracProba (cutoff a)) (𝓝[<] 1) (𝓝 (diracProba (cutoff 1))) :=
  (continuous_diracProba.tendsto _).comp (tendsto_cutoff.mono_left nhdsWithin_le_nhds)

-- Their restrictions to `[0, 1]` do not converge to that of the limit, which jumps at `1`.
example : ¬Tendsto (fun a ↦ (diracProba (cutoff a)).map (restrictUnit 1)) (𝓝[<] 1)
    (𝓝 ((diracProba (cutoff 1)).map (restrictUnit 1))) := by
  simp only [ProbabilityMeasure.map_diracProba (measurable_restrictUnit 1)]
  exact fun h ↦ not_tendsto_restrictUnit_cutoff (isEmbedding_diracProba.tendsto_nhds_iff.2 h)

-- The point masses at `1_{[2, ∞)}` and at the zero path have the same restriction to `[0, 1]`.
example : (diracProba (unitStep 2)).map (restrictUnit 1) =
      (diracProba (const (0 : ℝ))).map (restrictUnit 1) ∧
    diracProba (unitStep 2) ≠ diracProba (const (0 : ℝ)) := by
  constructor
  · simp only [ProbabilityMeasure.map_diracProba (measurable_restrictUnit 1),
      restrictUnit_unitStep_of_lt one_lt_two]
  · intro h
    simpa [unitStep_apply] using DFunLike.congr_fun (injective_diracProba h) 2

end TauCeti.Examples.SkorokhodUnitWeakConvergence
