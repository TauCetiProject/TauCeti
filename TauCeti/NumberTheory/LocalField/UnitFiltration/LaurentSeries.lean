/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.RingTheory.LaurentSeries.LocalField
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator

/-!
# The unit filtration of a Laurent series field

Over a finite field, the uniformizer `X` and the power series description of the ring of
integers turn the depth-`n` congruence into a power series expression for `u - 1`. At positive
depth this expression characterizes the unit subgroup
(`TauCeti.LaurentSeries.mem_unitFiltration_iff_exists_powerSeries`).
-/

public section

open ValuativeRel
open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

/-- If `u` belongs to the depth-`n` unit subgroup, then `u - 1 = X ^ n * g` for some
power series `g`. -/
theorem exists_powerSeries_of_mem_unitFiltration {k : Type*} [Field k] [Finite k]
    {n : ℕ} {u : k⸨X⸩ˣ} (hu : u ∈ unitFiltration k⸨X⸩ n) :
    ∃ g : k⟦X⟧, (u : k⸨X⸩) - 1 = ((unitX : k⸨X⸩ˣ) : k⸨X⸩) ^ n * (g : k⸨X⸩) := by
  obtain ⟨π, hπ, hπt⟩ := (isUniformizer_iff_exists_irreducible k⸨X⸩ unitX).mp
    (isUniformizer_unitX k)
  obtain ⟨v, hv, hvu⟩ := mem_unitFiltration_iff_exists.mp hu
  obtain ⟨a, ha⟩ := (TauCeti.IsLocalRing.mem_maximalIdeal_pow_iff_dvd hπ.maximalIdeal_eq).mp hv
  have ha' := a.property
  simp only [integer_eq_powerSeries_as_subring, _root_.LaurentSeries.powerSeries_as_subring,
    Subring.mem_map] at ha'
  obtain ⟨g, -, hg⟩ := ha'
  refine ⟨g, ?_⟩
  simpa only [map_sub, map_one, map_mul, map_pow, Subring.subtype_apply, hvu, hπt, hg]
    using congrArg (Subring.subtype 𝒪[k⸨X⸩]) ha

/-- At positive depth, a unit `u` belongs to the depth-`n` unit subgroup exactly when
`u - 1 = X ^ n * g` for some power series `g`. At depth zero the converse fails for `u = X`. -/
theorem mem_unitFiltration_iff_exists_powerSeries {k : Type*} [Field k] [Finite k]
    {n : ℕ} (hn : n ≠ 0) {u : k⸨X⸩ˣ} : u ∈ unitFiltration k⸨X⸩ n ↔
      ∃ g : k⟦X⟧, (u : k⸨X⸩) - 1 = ((unitX : k⸨X⸩ˣ) : k⸨X⸩) ^ n * (g : k⸨X⸩) := by
  refine ⟨exists_powerSeries_of_mem_unitFiltration, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨π, hπ, hπt⟩ := (isUniformizer_iff_exists_irreducible k⸨X⸩ unitX).mp
    (isUniformizer_unitX k)
  have hgi : (g : k⸨X⸩) ∈ 𝒪[k⸨X⸩] := by
    rw [integer_eq_powerSeries_as_subring]
    exact Subring.mem_map.mpr ⟨g, Subring.mem_top g, rfl⟩
  rw [mem_unitFiltration_iff_valuation_sub_one_le hn hπ, hg, map_mul, map_pow, hπt]
  exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).mp hgi)

end TauCeti.LaurentSeries
