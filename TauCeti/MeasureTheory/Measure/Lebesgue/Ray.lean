/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Neighbourhoods of `±∞` in `ℝ` have infinite volume

A set in `atTop` contains a ray `[a, ∞)`, and a set in `atBot` a ray `(-∞, a]`, so both have
infinite Lebesgue measure (`TauCeti.volume_eq_top_of_mem_atTop`,
`TauCeti.volume_eq_top_of_mem_atBot`). This is the hypothesis on the filter in Mathlib's
`MeasureTheory.IntegrableAtFilter.eq_zero_of_tendsto` and similar statements that a limit of an
integrable function at `±∞` vanishes.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A set in `atTop` contains a ray `[a, ∞)`, so it has infinite volume. -/
theorem volume_eq_top_of_mem_atTop {S : Set ℝ} (hS : S ∈ atTop) : volume S = ∞ := by
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hS
  exact measure_mono_top (fun s hs ↦ ha s hs) Real.volume_Ici

/-- A set in `atBot` contains a ray `(-∞, a]`, so it has infinite volume. -/
theorem volume_eq_top_of_mem_atBot {S : Set ℝ} (hS : S ∈ atBot) : volume S = ∞ := by
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hS
  exact measure_mono_top (fun s hs ↦ ha s hs) Real.volume_Iic

end TauCeti
