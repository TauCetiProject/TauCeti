/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Topology.UnitInterval.Rotate
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Rotations of the unit interval preserve Lebesgue measure

For every `u` in the unit interval `I = [0, 1]`, the rotation `t ↦ {u + t}` of `I`
(`unitInterval.rotate u`) preserves Lebesgue measure: it is a rotation of the circle `ℝ / ℤ`, read
in the representatives `[0, 1)`.

## Main statements

* `unitInterval.measurable_rotate`: the rotation by `u` is measurable.
* `unitInterval.measurePreserving_rotate`: the rotation by `u` preserves Lebesgue measure.
-/

public section

open MeasureTheory

namespace unitInterval

/-- The rotation of `[0, 1]` by `u` is measurable. -/
@[fun_prop]
theorem measurable_rotate (u : I) : Measurable (rotate u) := by
  refine measurableEmbedding_subtypeVal.measurable_comp_iff.1 ?_
  simp only [Function.comp_def, coe_rotate]
  exact (measurable_subtypeVal.const_add _).fract

/-- The rotation of `[0, 1]` by `u` preserves Lebesgue measure. -/
theorem measurePreserving_rotate (u : I) : MeasurePreserving (rotate u) := by
  refine ⟨measurable_rotate u, measurableEmbedding_subtypeVal.map_injective ?_⟩
  have h := TauCeti.measurePreserving_fract_add_restrict_Ico (u : ℝ)
  rw [restrict_Ico_eq_restrict_Icc] at h
  have hc : ((↑) : I → ℝ) ∘ rotate u = (fun t ↦ Int.fract (t + (u : ℝ))) ∘ ((↑) : I → ℝ) := by
    ext t
    simp [add_comm]
  rw [Measure.map_map measurable_subtypeVal (measurable_rotate u), hc,
    (h.comp measurePreserving_subtypeVal).map_eq, measurePreserving_subtypeVal.map_eq]

end unitInterval
