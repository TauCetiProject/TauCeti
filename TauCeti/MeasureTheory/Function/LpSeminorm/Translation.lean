/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# `MemLp` on a closed interval under translation

A function in `Lᵖ` on `[a, b]` translated by `c` is in `Lᵖ` on `[a - c, b - c]`
(`MeasureTheory.MemLp.comp_add_left_restrict_Icc`), the `MemLp` counterpart of
`IntervalIntegrable.comp_add_left`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.MemLp

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : ℝ → ε} {p : ENNReal}
  {a b : ℝ}

/-- A function in `Lᵖ` on `[a, b]`, translated by `c`, is in `Lᵖ` on `[a - c, b - c]`. -/
theorem comp_add_left_restrict_Icc (hf : MemLp f p (volume.restrict (Icc a b))) (c : ℝ) :
    MemLp (fun x ↦ f (c + x)) p (volume.restrict (Icc (a - c) (b - c))) := by
  have h := (measurePreserving_add_left volume c).restrict_preimage
    (measurableSet_Icc : MeasurableSet (Icc a b))
  rw [preimage_const_add_Icc] at h
  exact hf.comp_measurePreserving h

end MeasureTheory.MemLp
