/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Bounded support and almost everywhere norm bounds

In a proper seminormed group such as `ℝ` or `ℂ`, a measure has compact support exactly when it is
concentrated on a closed ball `‖x‖ ≤ r`: the support of a measure concentrated on the closed ball
lies in it, and the support of every measure on a hereditarily Lindelöf space is conull, so a
measure with bounded support is concentrated on a closed ball.

## Main results

* `MeasureTheory.Measure.isCompact_support_of_ae_norm_le`: a measure concentrated on `‖x‖ ≤ r`
  has compact support.
* `MeasureTheory.Measure.exists_ae_norm_le_of_isBounded_support`: a measure with bounded support,
  for instance compact support, is concentrated on `‖x‖ ≤ r` for some `r`.
-/

public section

namespace MeasureTheory.Measure

variable {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] {μ : Measure E}

/-- In a proper seminormed group, a measure concentrated on `‖x‖ ≤ r` has compact support. -/
theorem isCompact_support_of_ae_norm_le [ProperSpace E] {r : ℝ} (h : ∀ᵐ x ∂μ, ‖x‖ ≤ r) :
    IsCompact μ.support :=
  (isCompact_closedBall (0 : E) r).of_isClosed_subset isClosed_support
    (support_subset_of_isClosed Metric.isClosed_closedBall
      (h.mono fun _ ↦ mem_closedBall_zero_iff.2))

/-- In a hereditarily Lindelöf seminormed group, a measure with bounded support, for instance
compact support, is concentrated on `‖x‖ ≤ r` for some `r`. -/
theorem exists_ae_norm_le_of_isBounded_support [HereditarilyLindelofSpace E]
    (h : Bornology.IsBounded μ.support) : ∃ r, ∀ᵐ x ∂μ, ‖x‖ ≤ r := by
  obtain ⟨r, hr⟩ := h.subset_closedBall 0
  exact ⟨r, Filter.mem_of_superset support_mem_ae fun x hx ↦ mem_closedBall_zero_iff.1 (hr hx)⟩

end MeasureTheory.Measure
