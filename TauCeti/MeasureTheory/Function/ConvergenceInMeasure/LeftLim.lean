/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Convergence in measure and left limits

A process `X` indexed by a linear order with a first-countable order topology (such as `ℝ≥0`)
which is left continuous in measure at a time `u`, meaning that `X t → X u` in measure as
`t → u` from the left, has no fixed jump at `u`: almost every path has left limit `X u` at `u`
(`MeasureTheory.TendstoInMeasure.ae_leftLim_eq`). Along some sequence of times converging to `u`
from the left the values converge almost surely to `X u`, and this identifies the left limit
whenever it exists. When it does not, Mathlib's `Function.leftLim` falls back to the value `X u`.

This is the reason why Lévy processes, and more generally processes continuous in probability,
have no jumps at deterministic times.
-/

public section

open Filter Function
open scoped Topology

namespace MeasureTheory.TendstoInMeasure

/-- **No fixed jump times.** If `X t → X u` in measure as `t → u` from the left, then almost every
path of `X` has left limit `X u` at `u`. (A path without a left limit at `u` satisfies this through
the fallback value of `Function.leftLim`.) -/
theorem ae_leftLim_eq {Ω T E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace T] [LinearOrder T] [OrderTopology T] [FirstCountableTopology T]
    [EMetricSpace E] {X : T → Ω → E} {u : T} (h : TendstoInMeasure P X (𝓝[<] u) (X u)) :
    ∀ᵐ ω ∂P, leftLim (fun t ↦ X t ω) u = X u ω := by
  rcases eq_or_neBot (𝓝[<] u) with hu | hu
  · exact ae_of_all _ fun ω ↦ leftLim_eq_of_eq_bot _ hu
  -- Along some sequence of times converging to `u` from the left, the values converge almost
  -- surely to `X u`.
  obtain ⟨ns, hns, hae⟩ := h.exists_seq_tendsto_ae'
  filter_upwards [hae] with ω hω
  by_cases hl : ∃ l, Tendsto (fun t ↦ X t ω) (𝓝[<] u) (𝓝 l)
  · exact tendsto_nhds_unique ((tendsto_leftLim_of_tendsto hl).comp hns) hω
  · exact leftLim_eq_of_not_tendsto _ hl

end MeasureTheory.TendstoInMeasure
