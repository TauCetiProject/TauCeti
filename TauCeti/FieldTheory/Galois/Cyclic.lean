/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.Group.Units.Basic

/-!
# Cyclic Galois extensions

In a finite Galois extension `L/F` with cyclic Galois group, an intermediate field is determined
by its degree over `F`: a cyclic group has at most one subgroup of each index, and the Galois
correspondence identifies `[E : F]` with the index of the fixing subgroup of `E`.

## Main results

* `IntermediateField.eq_of_finrank_eq_of_isCyclic`: intermediate fields of a finite cyclic Galois
  extension with the same degree are equal.
* `TauCeti.exists_lt_finrank_eq_pow`: if `g` generates the automorphism group of a finite
  extension, every automorphism is `g ^ p` for some `p` below the degree.
* `TauCeti.exists_unitsMap_eq_of_smul_eq`: a unit of `L` fixed by a generator of `Gal(L/K)` comes
  from `K`.
-/

public section

open Module

namespace IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- In a finite Galois extension with cyclic Galois group, two intermediate fields of the same
degree are equal. -/
theorem eq_of_finrank_eq_of_isCyclic [FiniteDimensional F L] [IsGalois F L]
    [IsCyclic Gal(L/F)] {E₁ E₂ : IntermediateField F L} (h : finrank F E₁ = finrank F E₂) :
    E₁ = E₂ := by
  rw [← IsGalois.fixedField_fixingSubgroup E₁, ← IsGalois.fixedField_fixingSubgroup E₂]
  refine congrArg fixedField (IsCyclic.subgroup_eq_iff_index_eq.mpr ?_)
  rwa [← finrank_eq_fixingSubgroup_index, ← finrank_eq_fixingSubgroup_index]

end IntermediateField

namespace TauCeti

section FiniteDimensional

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- If `g` generates the automorphism group of a finite extension `L / K`, then every
automorphism is `g ^ p` for some `p` below the degree. -/
theorem exists_lt_finrank_eq_pow {g : L ≃ₐ[K] L}
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (τ : L ≃ₐ[K] L) :
    ∃ p < Module.finrank K L, τ = g ^ p := by
  classical
  obtain ⟨p, hp, hpτ⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg τ))
  refine ⟨p, lt_of_lt_of_le (Finset.mem_range.1 hp) ?_, hpτ.symm⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le

end FiniteDimensional

section FixedUnits

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {g : L ≃ₐ[K] L}
  (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

include hg in
/-- **A unit fixed by a generator comes from the base field**: if `g` generates `Gal(L/K)`, a unit
of `L` fixed by `g` is the image of a unit of `K`. -/
theorem exists_unitsMap_eq_of_smul_eq [IsGalois K L] {x : Lˣ} (hx : g • x = x) :
    ∃ a : Kˣ, Units.map (algebraMap K L : K →* L) a = x :=
  (mem_range_iff_exists_units_map_eq (algebraMap K L) x).1 <|
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (x : L)).2 fun σ ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg σ)
      have h : (g ^ k) • x = x := (MulAction.stabilizer _ x).zpow_mem hx k
      exact congr(((($h : Lˣ)) : L))

end FixedUnits

end TauCeti
