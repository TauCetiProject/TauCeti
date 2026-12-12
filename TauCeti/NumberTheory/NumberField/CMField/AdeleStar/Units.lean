/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Norm-one integral finite ideles

A norm-one integral finite idele lifts through the inclusion of the integral finite adeles.
-/

public section

open IsDedekindDomain FiniteAdeleRing NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A norm-one integral finite idele lifts to a unitary integral adele with the same
underlying finite adelic unit. -/
theorem exists_unitary_integralAdeles_of_integralUnits (x : integralUnits (𝓞 E) E)
    (hx : (x : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ)) :
    ∃ z : unitary (integralAdeles (𝓞 E) E),
      Units.map (integralAdeles (𝓞 E) E).val.toRingHom (Unitary.toUnits z) = (x : (𝔸ᶠ[E])ˣ) := by
  obtain ⟨u, hu⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge x.property
  have he : ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = (x : (𝔸ᶠ[E])ˣ) := by
    simpa [Units.coe_map] using congrArg Units.val hu
  have hunit : (u : integralAdeles (𝓞 E) E) ∈ unitary (integralAdeles (𝓞 E) E) := by
    have h := mem_unitary_units_iff.mp hx
    rw [Unitary.mem_iff] at h ⊢
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa only [Subalgebra.coe_mul, coe_star_integralAdeles, Subalgebra.coe_one, he] using h.1
    · simpa only [Subalgebra.coe_mul, coe_star_integralAdeles, Subalgebra.coe_one, he] using h.2
  let z : unitary (integralAdeles (𝓞 E) E) := ⟨u, hunit⟩
  have hz : Unitary.toUnits z = u := Units.ext (Unitary.val_toUnits_apply z)
  exact ⟨z, hz ▸ hu⟩

end TauCeti
