/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction

import TauCeti.Data.ENNReal.Inv
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Topology.UnitInterval.NNReal
import TauCeti.Topology.UnitInterval.OrderIso

/-!
# Billingsley's J1 metric on the unit interval is not complete

Billingsley's J1 distance on `D([0,1]; E)` makes the space complete only in the trivial case: if
`E` is separated, exactly when `E` has at most one point
(`TauCeti.CadlagUnit.completeSpace_iff_subsingleton`). In particular `D([0,1]; ℝ)` is not complete,
although `ℝ` is. This concerns the metric and not the topology, which is Polish when that of `E` is
(`TauCeti.CadlagUnit.polishSpace_iff`).

The obstruction is a jump that moves to time `0`. The path equal to `a` before time `u` and to `b`
from `u` on is `restrictUnit 1 (finStepPath ![u] ![a, b])`. For jump times `u` and `v` in `(0, 1)`,
two such paths are at distance at most `|u - v|`, because a time change of `[0,1]` sends `u` to `v`
and moves no time by much more than `|u - v|`
(`TauCeti.CadlagUnit.lipschitzOnWith_restrictUnit_finStepPath`). So these paths are Cauchy as
`u ↓ 0`. They do not converge unless `a` and `b` are inseparable
(`Filter.Tendsto.inseparable_of_tendsto_restrictUnit_finStepPath`), since the values of a limit
would be inseparable from `a` at time `0` and from `b` at all later times.

Distances that control the slopes of the time changes, and not only their displacement, are complete
when `E` is: that of Ethier and Kurtz on the half-line
(`TauCeti.Cadlag.completeSpace_j1PseudoEMetricSpace`), and Billingsley's distance
`TauCeti.CadlagUnit.j1LogEDist` on the unit interval, which defines the same topology as the J1
distance.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Example 12.2, p. 125, for the paths `1_{[0, 2⁻ⁿ)}`.
-/

public section

open Filter Set TauCeti.Cadlag Topology
open scoped NNReal unitInterval

namespace TauCeti.CadlagUnit

variable {E : Type*} [PseudoEMetricSpace E]

/-- The path on the unit interval that jumps once, from `a` to `b`, at an interior time `u`, is a
`1`-Lipschitz function of `u` for the J1 distance, whatever the size of the jump. The end points are
excluded: with the jump at time `0` the path is constant, equal to `b`, and with the jump at time
`1` it takes the value `a` before the final time and the value `b` at the final time. -/
theorem lipschitzOnWith_restrictUnit_finStepPath (a b : E) :
    LipschitzOnWith 1 (fun u : ℝ≥0 ↦ restrictUnit 1 (finStepPath ![u] ![a, b])) (Ioo 0 1) := by
  rintro _ hu _ hv
  obtain ⟨u, rfl⟩ := unitInterval.mem_range_toNNReal.2 hu.2.le
  obtain ⟨v, rfl⟩ := unitInterval.mem_range_toNNReal.2 hv.2.le
  rw [mem_Ioo, ← unitInterval.toNNReal_zero, ← unitInterval.toNNReal_one,
    unitInterval.toNNReal_lt_toNNReal, unitInterval.toNNReal_lt_toNNReal] at hu hv
  rw [ENNReal.coe_one, one_mul, unitInterval.isometry_toNNReal.edist_eq]
  refine ENNReal.le_of_forall_nnreal_gt fun c hc ↦ ?_
  -- Align the two paths by a time change that sends `u` to `v`.
  obtain ⟨r, hr, hrc⟩ :=
    unitInterval.exists_orderIso_apply_eq_dist_lt hu hv (dist_lt_coe.2 (edist_lt_coe.1 hc))
  refine edist_le_of_orderIso r (fun t ↦ (edist_lt_coe.2 (dist_lt_coe.1 (hrc t))).le) fun t ↦ ?_
  have : r t < v ↔ t < u := by rw [← hr, r.lt_iff_lt]
  simp only [restrictUnit_apply, one_mul, coe_finStepPath_one, unitInterval.toNNReal_lt_toNNReal,
    this, edist_self, zero_le]

/-- As their jump time tends to `0` from the right, the paths that jump once from `a` to `b` are
Cauchy for the J1 distance. -/
theorem cauchy_map_restrictUnit_finStepPath (a b : E) :
    Cauchy (map (fun u ↦ restrictUnit 1 (finStepPath ![u] ![a, b])) (𝓝[>] (0 : ℝ≥0))) :=
  (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
    (lipschitzOnWith_restrictUnit_finStepPath a b).uniformContinuousOn
    (le_principal_iff.2 (Ioo_mem_nhdsGT one_pos))

/-- If paths that jump once from `a` to `b`, at positive times tending to `0`, converge along a
nontrivial filter, then `a` and `b` are inseparable. -/
theorem _root_.Filter.Tendsto.inseparable_of_tendsto_restrictUnit_finStepPath {ι : Type*}
    {l : Filter ι} [l.NeBot] {a b : E} {u : ι → ℝ≥0} (hu : Tendsto u l (𝓝[>] 0)) {y : CadlagUnit E}
    (h : Tendsto (fun i ↦ restrictUnit 1 (finStepPath ![u i] ![a, b])) l (𝓝 y)) :
    Inseparable a b := by
  -- Extended to the half-line, the paths with a jump time below `1` are the half-line step paths.
  refine hu.inseparable_of_tendsto_finStepPath (y := extendUnit y)
    (((continuous_extendUnit.tendsto y).comp h).congr' ?_)
  filter_upwards [(tendsto_nhdsWithin_iff.1 hu).1.eventually_lt_const one_pos] with i hi
  rw [Function.comp_apply, extendUnit_restrictUnit_one]
  ext t
  simp only [stop_apply, coe_finStepPath_one, min_lt_iff, hi.not_gt, or_false]

/-- For the J1 distance, the càdlàg paths on the unit interval form a complete space exactly when
the topology of the state space is trivial. -/
theorem completeSpace_iff_indiscreteTopology :
    CompleteSpace (CadlagUnit E) ↔ IndiscreteTopology E := by
  refine ⟨fun _ ↦ .of_forall_inseparable fun a b ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := CompleteSpace.complete (cauchy_map_restrictUnit_finStepPath a b)
    exact tendsto_id.inseparable_of_tendsto_restrictUnit_finStepPath hy
  · have : IndiscreteTopology (CadlagUnit E) := .of_forall_inseparable fun f g ↦
      EMetric.inseparable_iff.2 <| nonpos_iff_eq_zero.1 <| edist_le_of_forall_edist_le fun t ↦
        (EMetric.inseparable_iff.1 (Inseparable.all (f t) (g t))).le
    infer_instance

/-- **Completeness of Billingsley's J1 metric.** For the J1 distance, the càdlàg paths on the unit
interval with values in a separated space `E` form a complete space exactly when `E` has at most one
point. -/
theorem completeSpace_iff_subsingleton [T0Space E] :
    CompleteSpace (CadlagUnit E) ↔ Subsingleton E := by
  rw [completeSpace_iff_indiscreteTopology, subsingleton_iff_indiscreteTopology]

end TauCeti.CadlagUnit
