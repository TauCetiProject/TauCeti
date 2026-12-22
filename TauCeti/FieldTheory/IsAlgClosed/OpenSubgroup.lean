/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Fixed fields of open subgroups over an algebraically closed field

Let `Ω` be an algebraically closed field over a perfect field `K`. The extension may be
transcendental, as for `ℂ / ℚ`, so the infinite Galois correspondence does not apply. A perfect
intermediate field is still the fixed field of its fixing subgroup, and the fixed field of an open
subgroup of `Gal(Ω/K)` for the Krull topology is finite over `K`.

So the field of definition of an object over `ℂ` is a number field as soon as the automorphisms
of `ℂ` preserving the object form an open subgroup. That such a subgroup is recovered from its
fixed field needs no hypothesis on the extension; see
`IntermediateField.fixingSubgroup_fixedField_of_fixingSubgroup_le_of_finiteDimensional`.

## Main results

* `TauCeti.IsAlgClosed.fixedField_fixingSubgroup`: a perfect intermediate field is the fixed field
  of its fixing subgroup.
* `TauCeti.IsAlgClosed.finiteDimensional_fixedField_of_isOpen`: the fixed field of an open subgroup
  is finite over `K`.
-/

public section

open IntermediateField

namespace TauCeti.IsAlgClosed

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- A perfect intermediate field of an algebraically closed extension is the fixed field of its
fixing subgroup. The extension need not be algebraic. -/
@[simp]
theorem fixedField_fixingSubgroup (E : IntermediateField K Ω) [PerfectField E] :
    fixedField E.fixingSubgroup = E := by
  refine le_antisymm (fun x hx ↦ ?_) ((le_fixedField_iff_le_fixingSubgroup _ _).mpr le_rfl)
  rw [mem_fixedField_iff] at hx
  obtain ⟨y, rfl⟩ := (mem_range_algebraMap_iff_fixed (K := E) x).mpr fun τ ↦
    hx _ (E.fixingSubgroupEquiv.symm τ).property
  exact y.property

/-- The fixed field of an open subgroup of the automorphisms of an algebraically closed field
over a perfect field is finite over the base. -/
theorem finiteDimensional_fixedField_of_isOpen [PerfectField K] {H : Subgroup Gal(Ω/K)}
    (hH : IsOpen (H : Set Gal(Ω/K))) : FiniteDimensional K (fixedField H) := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K Ω _).mp (hH.mem_nhds H.one_mem)
  have : PerfectField E := Algebra.IsAlgebraic.perfectField (K := K)
  have hle : fixedField H ≤ E := (fixedField_le hE).trans (fixedField_fixingSubgroup E).le
  exact FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion_injective hle)

end TauCeti.IsAlgClosed
