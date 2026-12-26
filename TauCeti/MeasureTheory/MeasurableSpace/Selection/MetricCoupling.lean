/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.EMetricSpace.MetricCoupling
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Measurable selections across a metric coupling

Let `f` be a metric coupling of two extended pseudometric spaces `X` and `Y`
(`TauCeti.IsMetricCoupling`), where the open sets of `X` are measurable and `Y` is separable. If
every point of `X` is at cross distance less than `δ` from some point of `Y`, then such a point can
be chosen measurably (`TauCeti.IsMetricCoupling.exists_measurable_forall_lt`). The resulting map
transports measures from `X` to `Y` while moving every point by less than `δ` across the coupling.
-/

public section

open Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-- If every point of `X` is at cross distance less than `δ` from some point of the separable space
`Y`, such a point can be chosen measurably. -/
theorem IsMetricCoupling.exists_measurable_forall_lt {X Y : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [PseudoEMetricSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] {f : X → Y → ℝ≥0∞} {δ : ℝ≥0∞} (hf : IsMetricCoupling f)
    (h : ∀ x, ∃ y, f x y < δ) :
    ∃ T : X → Y, Measurable T ∧ ∀ x, f x (T x) < δ :=
  exists_measurable_forall_mem_of_isOpen (M := fun x ↦ {y | f x y < δ})
    (fun x ↦ isOpen_lt (hf.continuous.comp (.prodMk_right x)) continuous_const) h
    fun y ↦ (isOpen_lt (hf.continuous.comp (.prodMk_left y)) continuous_const).measurableSet

end TauCeti
