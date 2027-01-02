/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic

/-!
# Compatibility of local-field structures in towers

Let `K` and `L` be nonarchimedean local fields in a tower `N/L/K`. A valuation on the
commutative ring `N` extending that of `K` also extends that of `L`. This requires neither
algebraicity nor a topology on `N`.

For an algebraic field extension `M/K` in a tower `M/L/K`, the valuative relation and
topology constructed on `M` are independent of whether the construction starts from
`K` or from `L`.

The norms themselves are not asserted equal: the normalized absolute values on `K` and `L`
can have different normalizations. Uniqueness of the extended valuative relation identifies
their orders, and hence their topologies.

## Main results

* `ValuativeExtension.of_isNonarchimedeanLocalField_tower` transfers the valuation
  extension property from the ground field to the intermediate local field.
* `TauCeti.algebraicExtensionValuativeRel_tower`: equality of the constructed valuative relations.
* `TauCeti.algebraicExtensionNormedFieldTopology_tower`: equality of the constructed topologies.
* `TauCeti.algebraicExtension_valuativeExtension_tower`: the construction over `K` also extends
  the valuative relation on `L`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §4 (uniqueness of extended valuations).
-/

public section

namespace TauCeti

/-- For a tower through a second local field, every valuative extension of the base
extends the valuation of the intermediate field. No topology or algebraicity is
required on the top ring. -/
theorem _root_.ValuativeExtension.of_isNonarchimedeanLocalField_tower
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    {N : Type*} [CommRing N] [ValuativeRel N] [Algebra K N] [ValuativeExtension K N]
    [Algebra L N] [IsScalarTower K L N] : ValuativeExtension L N := by
  have := ValuativeExtension.of_isNonarchimedeanLocalField K L
  have := finite_of_valuativeExtension K L
  exact .of_isScalarTower (K := K)

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]
  [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Algebra.IsAlgebraic K M]

/-- Extending the valuative relation through an intermediate local field agrees with
extending it directly from the base field. No valuative relation on `M` is assumed. -/
theorem algebraicExtensionValuativeRel_tower :
    letI := Algebra.IsAlgebraic.tower_top (K := K) (A := M) L
    algebraicExtensionValuativeRel K M = algebraicExtensionValuativeRel L M := by
  have := Algebra.IsAlgebraic.tower_top (K := K) (A := M) L
  let _ := algebraicExtensionValuativeRel L M
  have := algebraicExtension_valuativeExtension L M
  have := ValuativeExtension.trans K L M
  exact algebraicExtensionValuativeRel_eq K M

/-- The spectral-norm topology on an algebraic extension is unchanged when constructed through
an intermediate local field. No topology on `M` is assumed. -/
theorem algebraicExtensionNormedFieldTopology_tower :
    letI := Algebra.IsAlgebraic.tower_top (K := K) (A := M) L
    algebraicExtensionNormedFieldTopology K M = algebraicExtensionNormedFieldTopology L M := by
  have := Algebra.IsAlgebraic.tower_top (K := K) (A := M) L
  let _ := algebraicExtensionValuativeRel L M
  let _ := algebraicExtensionNormedFieldTopology L M
  have := algebraicExtension_isValuativeTopology L M
  have : ValuativeExtension K M := by
    have h := algebraicExtension_valuativeExtension K M
    rw [algebraicExtensionValuativeRel_tower K L M] at h
    exact h
  exact algebraicExtensionNormedFieldTopology_eq K M

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- With the valuative relation constructed directly over `K`, the top field of an algebraic
tower is a valuative extension of the intermediate field as well. No topology or local-field
structure on the intermediate field is needed. -/
theorem algebraicExtension_valuativeExtension_tower :
    let _ := algebraicExtensionValuativeRel K M
    ValuativeExtension L M := by
  have := Algebra.IsAlgebraic.tower_bot K L M
  let _ := algebraicExtensionValuativeRel K M
  have := algebraicExtension_valuativeExtension K M
  exact ValuativeExtension.of_isScalarTower (K := K) (M := L) (N := M)

end TauCeti
