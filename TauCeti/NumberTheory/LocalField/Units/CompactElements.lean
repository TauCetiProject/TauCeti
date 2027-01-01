/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.Topology.Algebra.Group.Generation.CompactSubgroups

/-!
# Compact elements of the multiplicative group of a local field

Let `K` be a nonarchimedean local field. The group `U(K,0) = 𝒪[K]ˣ` is compact, and the normalized
valuation `Kˣ → ℤ`, whose kernel it is, is trivial on compact elements because `ℤ` is discrete and
torsion-free. So the compact elements of `Kˣ` are the units of the valuation ring. Since `Kˣ` is
commutative, these elements are the whole subgroup `TauCeti.generatedByCompactSubgroups Kˣ`.

## Main results

* `TauCeti.generatedByCompactSubgroups_units_eq_unitFiltration_zero`: `U(K,0)` is the group of
  compact elements of `Kˣ`.
-/

public section

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The compact elements of `Kˣ` are the units `U(K,0) = 𝒪[K]ˣ` of the valuation ring. -/
theorem generatedByCompactSubgroups_units_eq_unitFiltration_zero :
    generatedByCompactSubgroups Kˣ = unitFiltration K 0 :=
  le_antisymm (((normalizedValuation K).generatedByCompactSubgroups_le_ker
    (continuous_normalizedValuation K)).trans_eq (ker_normalizedValuation K))
    ((unitFiltration K 0).le_generatedByCompactSubgroups (isCompact_unitFiltration 0))

end TauCeti
