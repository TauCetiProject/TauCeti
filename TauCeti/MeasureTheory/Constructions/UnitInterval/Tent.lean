/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Topology.UnitInterval.Basic

/-!
# The tent map preserves Lebesgue measure

The tent map `t ↦ min (2 t) (2 - 2 t)` of the unit interval `[0, 1]` (`TauCeti.iccTent`) maps each
half of the interval affinely onto the whole interval, at speed `2`. So it preserves Lebesgue
measure: the points sent to `[a, 1]` are those of `[a / 2, 1 - a / 2]`, an interval of the same
length.

## Main statement

* `TauCeti.measurePreserving_iccTent`: the tent map preserves Lebesgue measure.
-/

public section

open MeasureTheory Set unitInterval

namespace TauCeti

/-- The tent map of `[0, 1]` preserves Lebesgue measure. -/
theorem measurePreserving_iccTent : MeasurePreserving (iccTent : I → I) := by
  refine ⟨continuous_iccTent.measurable, Measure.ext_of_Ici _ _ fun a ↦ ?_⟩
  -- the tent map is at least `a` exactly between `a / 2` and `1 - a / 2`
  have h : (iccTent : I → I) ⁻¹' Ici a = Icc (half * a) (σ (half * a)) := by
    ext t
    simp only [mem_preimage, mem_Ici, mem_Icc, ← Subtype.coe_le_coe, coe_iccTent, le_min_iff,
      Icc.coe_mul, coe_symm_eq, coe_half]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [Measure.map_apply continuous_iccTent.measurable measurableSet_Ici, volume_Ici, h, volume_Icc,
    coe_symm_eq, Icc.coe_mul, coe_half]
  congr 1
  ring

end TauCeti
