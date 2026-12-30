/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-!
# Mutual singularity and images of measures

Measures whose images under one map are mutually singular are mutually singular
(`MeasureTheory.Measure.MutuallySingular.of_map`). So two laws on a space of paths are told apart by
any measurable functional of the path which tells its two laws apart.
-/

public section

namespace MeasureTheory.Measure.MutuallySingular

/-- Two measures are mutually singular if their images under one map are. -/
theorem of_map {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ ν : Measure α} {f : α → β} (hμ : AEMeasurable f μ)
    (hν : AEMeasurable f ν) (h : μ.map f ⟂ₘ ν.map f) : μ ⟂ₘ ν := by
  obtain ⟨s, hs, h₁, h₂⟩ := h
  rw [Measure.map_apply_of_aemeasurable hμ hs] at h₁
  rw [Measure.map_apply_of_aemeasurable hν hs.compl] at h₂
  exact .mk h₁ h₂ (by simp)

end MeasureTheory.Measure.MutuallySingular
