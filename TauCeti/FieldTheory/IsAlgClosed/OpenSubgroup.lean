/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Fixed fields of open subgroups over an algebraically closed field

Let `Ω` be an algebraically closed field over a perfect field `K`. The extension may be
transcendental, as for `ℂ / ℚ`, so the infinite Galois correspondence does not apply. A perfect
intermediate field is still the fixed field of its fixing subgroup, by
`IntermediateField.fixedField_fixingSubgroup`, and the fixed field of an open subgroup of
`Gal(Ω/K)` for the Krull topology is finite over `K`.

So if the automorphisms of `ℂ` preserving an object form an open subgroup, the fixed field of that
subgroup is a number field. This says nothing about whether the object descends to it. That an open
subgroup is recovered from its fixed field needs no hypothesis on the extension; see
`IntermediateField.fixingSubgroup_fixedField_of_fixingSubgroup_le_of_finiteDimensional`.

## Main results

* `TauCeti.IsAlgClosed.finiteDimensional_fixedField_of_isOpen`: the fixed field of an open subgroup
  is finite over `K`.
-/

public section

open IntermediateField

namespace TauCeti.IsAlgClosed

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- The fixed field of an open subgroup of the automorphisms of an algebraically closed field
over a perfect field is finite over the base. -/
theorem finiteDimensional_fixedField_of_isOpen [PerfectField K] {H : Subgroup Gal(Ω/K)}
    (hH : IsOpen (H : Set Gal(Ω/K))) : FiniteDimensional K (fixedField H) := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp (hH.mem_nhds H.one_mem)
  have : PerfectField E := Algebra.IsAlgebraic.perfectField (K := K)
  have hle : fixedField H ≤ E := (fixedField_le hE).trans (fixedField_fixingSubgroup E).le
  exact FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion_injective hle)

end TauCeti.IsAlgClosed
