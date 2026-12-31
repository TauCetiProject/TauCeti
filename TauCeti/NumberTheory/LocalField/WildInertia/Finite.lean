/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RamificationGroup
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup

/-!
# Wild inertia of a finite extension as the largest `p`-subgroup of inertia

Let `L/K` be a finite extension of nonarchimedean local fields of residue characteristic `p`. The
wild inertia group `G_1` is a normal `p`-subgroup of the inertia group `G_0` whose index is prime to
`p`, so it contains every `p`-subgroup of `G_0`. This recognizes wild inertia inside inertia without
reference to the filtration.

## Main results

* `TauCeti.LocalFieldsRamification.isPGroup_lowerRamificationGroup_one`: `G_1` is a `p`-group.
* `TauCeti.LocalFieldsRamification.isPGroup_iff_le_lowerRamificationGroup_one`: a subgroup of `G_0`
  is a `p`-group if and only if it lies in `G_1`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
-/

public section

open ValuativeRel

namespace TauCeti.LocalFieldsRamification

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] (p : ℕ) [CharP 𝓀[L] p]

/-- The first lower ramification group is a `p`-group, for `p` the residue characteristic. -/
theorem isPGroup_lowerRamificationGroup_one : IsPGroup p (lowerRamificationGroup K L 1) := by
  rw [lowerRamificationGroup_def]
  exact isPGroup_ramificationGroup (L := L) (L ≃ₐ[K] L) p one_pos

variable {K L p} in
/-- A subgroup of inertia is a `p`-group, for `p` the residue characteristic, if and only if it is
contained in wild inertia. -/
theorem isPGroup_iff_le_lowerRamificationGroup_one {H : Subgroup (L ≃ₐ[K] L)}
    (hH : H ≤ lowerRamificationGroup K L 0) :
    IsPGroup p H ↔ H ≤ lowerRamificationGroup K L 1 := by
  refine ⟨fun hp ↦ ?_, (isPGroup_lowerRamificationGroup_one K L p).to_le⟩
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[L] p⟩
  by_contra h
  refine not_dvd_index_ramificationGroup_one (L := L) (L ≃ₐ[K] L) p
    ((hp.dvd_index_subgroupOf h).trans ?_)
  rw [← lowerRamificationGroup_def, ← lowerRamificationGroup_def, ← Subgroup.relIndex,
    ← Subgroup.relIndex_subgroupOf hH]
  exact Subgroup.relIndex_dvd_index_of_normal _ _

end TauCeti.LocalFieldsRamification
