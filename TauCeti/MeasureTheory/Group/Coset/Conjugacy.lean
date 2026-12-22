/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.GroupTheory.Coset.Conjugacy.Orbit

/-!
# Measurability of the conjugacy orbit map

For a subgroup `H` centralizing `γ`, the map `H x ↦ x⁻¹ γ x` is measurable for the quotient
σ-algebra on right cosets. This allows a measure on the cosets to be pushed forward to the
conjugacy class.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] {H : Subgroup G} {γ : G}

/-- The orbit map on right cosets is measurable for the quotient measurable space. -/
@[fun_prop]
theorem measurable_conjugacyOrbitMap [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (hH : H ≤ centralizer {γ}) : Measurable (H.conjugacyOrbitMap hH) := by
  apply measurable_from_quotient.mpr
  simp only [Function.comp_def, Quotient.mk'', conjugacyOrbitMap_mk]
  fun_prop

end Subgroup
