/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic Galois extensions

In a finite Galois extension `L/F` with cyclic Galois group, an intermediate field is determined
by its degree over `F`: a cyclic group has at most one subgroup of each index, and the Galois
correspondence identifies `[E : F]` with the index of the fixing subgroup of `E`.

## Main results

* `IntermediateField.eq_iff_finrank_eq_of_isCyclic`: intermediate fields of a finite cyclic
  Galois extension are equal if and only if they have the same degree.
* `AlgEquiv.mem_zpowers_iff_exists_lt_finrank_eq_pow`: an automorphism `τ` of a finite extension
  is a power of `g` if and only if it is `g ^ p` for some `p` below the degree.
-/

public section

open Module

namespace IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- In a finite Galois extension with cyclic Galois group, two intermediate fields are equal if
and only if they have the same degree. -/
theorem eq_iff_finrank_eq_of_isCyclic [FiniteDimensional F L] [IsGalois F L]
    [IsCyclic Gal(L/F)] {E₁ E₂ : IntermediateField F L} :
    E₁ = E₂ ↔ finrank F E₁ = finrank F E₂ := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← IsGalois.fixedField_fixingSubgroup E₁, ← IsGalois.fixedField_fixingSubgroup E₂]
  refine congrArg fixedField (IsCyclic.subgroup_eq_iff_index_eq.mpr ?_)
  rwa [← finrank_eq_fixingSubgroup_index, ← finrank_eq_fixingSubgroup_index]

end IntermediateField

namespace AlgEquiv

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- An automorphism `τ` of a finite extension `L / K` is a power of `g` if and only if it is
`g ^ p` for some `p` below the degree. -/
theorem mem_zpowers_iff_exists_lt_finrank_eq_pow {g τ : L ≃ₐ[K] L} :
    τ ∈ Subgroup.zpowers g ↔ ∃ p < finrank K L, τ = g ^ p := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨p, _, hp⟩ ↦ hp ▸ Subgroup.npow_mem_zpowers g p⟩
  obtain ⟨p, hp, hpτ⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 h)
  exact ⟨p, (Finset.mem_range.1 hp).trans_le (orderOf_le_card_univ.trans card_le), hpτ.symm⟩

end AlgEquiv
