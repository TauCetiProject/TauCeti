/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.NumberTheory.LocalField.UnitFiltration.ProP

/-!
# The pro-order of the unit groups of a local field

Let `K` be a nonarchimedean local field with residue field of order `q`, and let `A` be a semiring
in which `q` is a unit. The groups `U(K,i)` for `i ≥ 1` are pro-`p` for the prime `p` dividing
`q`, so they have invertible pro-order in `A`. They form a neighbourhood basis of `1` in `Kˣ`. The
index of `U(K,1)` in `U(K,0) = 𝒪[K]ˣ` is `q - 1`, so `𝒪[K]ˣ` has invertible pro-order in `A` if
and only if `q - 1` is a unit in `A`.

## Main results

* `TauCeti.hasUnitProOrder_unitFiltration_succ`: `U(K,i+1)` has invertible pro-order.
* `TauCeti.hasUnitProOrder_unitFiltration_zero_iff`: `𝒪[K]ˣ` has invertible pro-order if and only if
  `q - 1` is a unit.
* `TauCeti.hasCofinalUnitProOrder_units`: the compact open subgroups of `Kˣ` of invertible pro-order
  form a neighbourhood basis of `1`.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {A : Type*} [Semiring A]

/-- If the order of the residue field is a unit in `A`, then the groups `U(K,i+1)` of principal
units have invertible pro-order in `A`. -/
theorem hasUnitProOrder_unitFiltration_succ (hq : IsUnit (Nat.card 𝓀[K] : A)) (i : ℕ) :
    HasUnitProOrder A (unitFiltration K (i + 1)) := by
  have : CompactSpace (unitFiltration K (i + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_unitFiltration _)
  let := Fintype.ofFinite 𝓀[K]
  -- The residue characteristic divides `q`, so it is a unit in `A`.
  exact (isProP_unitFiltration_succ (ringChar 𝓀[K]) i).hasUnitProOrder <| hq.natCast_of_dvd <|
    (ringChar.spec _ _).1 (by rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero])

/-- Suppose that the order `q` of the residue field is a unit in `A`. The unit group
`U(K,0) = 𝒪[K]ˣ` has invertible pro-order in `A` if and only if `q - 1` is a unit in `A`. -/
theorem hasUnitProOrder_unitFiltration_zero_iff (hq : IsUnit (Nat.card 𝓀[K] : A)) :
    HasUnitProOrder A (unitFiltration K 0) ↔ IsUnit ((Nat.card 𝓀[K] - 1 : ℕ) : A) := by
  have : CompactSpace (unitFiltration K 0) :=
    isCompact_iff_compactSpace.1 (isCompact_unitFiltration _)
  have hindex : ((unitFiltration K 1).subgroupOf (unitFiltration K 0)).index =
      Nat.card 𝓀[K] - 1 := relIndex_unitFiltration_one_zero
  rw [← hindex]
  refine ⟨fun h ↦ h.isUnit_index ((isOpen_unitFiltration 1).preimage continuous_subtypeVal),
    HasUnitProOrder.of_subgroup_of_isUnit_index ?_⟩
  exact (Subgroup.hasUnitProOrder_subgroupOf_iff (unitFiltration_antitone zero_le_one)).2
    (hasUnitProOrder_unitFiltration_succ hq 0)

variable (K) in
/-- If the order of the residue field is a unit in `A`, then the compact open subgroups of `Kˣ` of
invertible pro-order in `A` form a neighbourhood basis of `1`. -/
theorem hasCofinalUnitProOrder_units (hq : IsUnit (Nat.card 𝓀[K] : A)) :
    HasCofinalUnitProOrder A Kˣ := by
  rw [hasCofinalUnitProOrder_iff]
  intro s hs
  obtain ⟨i, -, hi⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.1 hs
  exact ⟨⟨unitFiltration K (i + 1), isOpen_unitFiltration _⟩, isCompact_unitFiltration _,
    hasUnitProOrder_unitFiltration_succ hq i,
    (SetLike.coe_subset_coe.2 (unitFiltration_antitone i.le_succ)).trans hi⟩

end TauCeti
