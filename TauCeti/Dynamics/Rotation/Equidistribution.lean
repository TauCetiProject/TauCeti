/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Probability.Process.Empirical.Measure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Dynamics.Ergodic.EmpiricalMeasure.Basic
import TauCeti.Dynamics.Ergodic.RotationUniquelyErgodic
import TauCeti.Dynamics.Ergodic.UniquelyErgodic
import TauCeti.Dynamics.Rotation.Orbit

/-!
# Empirical measures of circle rotations

`AddCircle.empiricalMeasure_add_nsmul_eq_empiricalMeasure_add` identifies the empirical measure
of a finite segment of a circle rotation with `MeasureTheory.empiricalMeasure`, using
`TauCeti.Probability.empiricalMeasure_iterate_toMeasure`.

`TauCeti.Rotation.tendsto_empiricalMeasure_nsmul` uses that identity and
`TauCeti.UniquelyErgodic.tendstoUniformly_birkhoffAverage` to prove equidistribution for
infinite-order rotations at any positive period.

`TauCeti.Rotation.tendsto_empiricalMeasure_nsmul_iff` adds the converse: a point of finite order
has a finite orbit, which is not dense, while a weak limit of empirical measures that charges
every nonempty open set forces a dense orbit
(`TauCeti.Probability.denseRange_of_tendsto_empiricalMeasure`). So the orbit of a point is
equidistributed exactly when the point has infinite order.
-/

public section

namespace AddCircle

/-- The measure underlying `TauCeti.Probability.empiricalMeasure` of the first `N + 1` points
`x₀ + n • a` is `MeasureTheory.empiricalMeasure` for the translation `(a + ·)` at `x₀`. -/
theorem empiricalMeasure_add_nsmul_eq_empiricalMeasure_add {T : ℝ}
    [MeasurableSpace (AddCircle T)] (x₀ a : AddCircle T) (N : ℕ) :
    (TauCeti.Probability.empiricalMeasure (fun n : ℕ ↦ x₀ + n • a) N :
      MeasureTheory.Measure (AddCircle T)) = MeasureTheory.empiricalMeasure (a + ·) x₀ N := by
  simpa only [add_left_iterate_apply, add_comm (x₀ : AddCircle T)] using
    TauCeti.Probability.empiricalMeasure_iterate_toMeasure (a + ·) x₀ N

end AddCircle

namespace TauCeti.Rotation

open Filter MeasureTheory
open scoped Topology

/-- On a circle of positive period, the empirical measures of the nonnegative multiples of a
point of infinite additive order converge weakly to the normalized Haar measure
`AddCircle.haarAddCircle`. -/
theorem tendsto_empiricalMeasure_nsmul {T : ℝ} [Fact (0 < T)] {a : AddCircle T}
    (ha : addOrderOf a = 0) :
    Tendsto (Probability.empiricalMeasure (fun n : ℕ ↦ n • a)) atTop
      (𝓝 (AddCircle.haarAddCircle (T := T)).toProbabilityMeasure) := by
  have hrot : UniquelyErgodic (a + · : AddCircle T → AddCircle T) :=
    uniquelyErgodic_add_left_of_denseRange_zsmul (AddCircle.denseRange_zsmul_iff.mpr ha)
  have hHaar : (AddCircle.haarAddCircle (T := T)).toProbabilityMeasure ∈
      invariantProbabilities (a + · : AddCircle T → AddCircle T) :=
    mem_invariantProbabilities.mpr (measurePreserving_add_left AddCircle.haarAddCircle a)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  have h := hrot.tendstoUniformly_birkhoffAverage (continuous_const_add a) hHaar
    f.toContinuousMap
  refine ((h.tendsto_at 0).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  have horbit : (Probability.empiricalMeasure (fun k : ℕ ↦ k • a) n :
      Measure (AddCircle T)) = MeasureTheory.empiricalMeasure (a + ·) 0 n := by
    simpa only [zero_add] using AddCircle.empiricalMeasure_add_nsmul_eq_empiricalMeasure_add 0 a n
  rw [horbit, integral_empiricalMeasure_eq_birkhoffAverage_real]
  simp only [Function.comp_apply, BoundedContinuousFunction.coe_toContinuousMap]

/-- **Weyl's equidistribution theorem on a circle of any period, with its converse.** The
empirical measures of the nonnegative multiples of a point `a` of `AddCircle T` converge weakly to
the normalized Haar measure exactly when `a` has infinite additive order. -/
theorem tendsto_empiricalMeasure_nsmul_iff {T : ℝ} [Fact (0 < T)] {a : AddCircle T} :
    Tendsto (Probability.empiricalMeasure (fun n : ℕ ↦ n • a)) atTop
        (𝓝 (AddCircle.haarAddCircle (T := T)).toProbabilityMeasure) ↔
      addOrderOf a = 0 := by
  refine ⟨fun h ↦ ?_, tendsto_empiricalMeasure_nsmul⟩
  -- The Haar probability measure charges every nonempty open set.
  have : ((AddCircle.haarAddCircle (T := T)).toProbabilityMeasure :
      Measure (AddCircle T)).IsOpenPosMeasure := by
    rw [Measure.coe_toProbabilityMeasure]
    infer_instance
  exact AddCircle.denseRange_nsmul_iff.1 (Probability.denseRange_of_tendsto_empiricalMeasure h)

end TauCeti.Rotation
