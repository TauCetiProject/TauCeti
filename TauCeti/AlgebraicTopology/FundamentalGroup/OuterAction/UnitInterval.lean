/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.LinearOrder
public import TauCeti.Topology.UnitInterval.Contractible

/-!
# The outer action of the mapping classes of the unit interval is not injective

The outer action `Ψ_x : Mod^±(X) → Out(π₁(X, x))` of ambient mapping classes, through ordinary
isotopy classes, need not be injective. For the unit interval `I = [0, 1]` the fundamental group
is trivial, so `Out(π₁(I, x))` is trivial and `Ψ_x` is the trivial homomorphism
(`TauCeti.mappingClassOuterAction_eq_one`), while the flip `t ↦ 1 - t` is not ambient isotopic to
the identity, so `Mod^±(I)` has two elements
(`TauCeti.natCard_ambientMappingClassGroup_unitInterval`). Hence `Ψ_x` is not injective on
`Mod^±(I)`.

## Main results

* `TauCeti.not_injective_mappingClassOuterAction_comp_toMappingClassGroupFull_unitInterval`:
  `Ψ_x` is not injective on the ambient mapping classes of `I`.
-/

public section

open unitInterval

namespace TauCeti

/-- **`Ψ_x` is not injective on `Mod^±(I)`.** The outer action of ambient mapping classes of the
unit interval, through ordinary isotopy classes, is trivial, while the flip represents a
nontrivial ambient mapping class. -/
theorem not_injective_mappingClassOuterAction_comp_toMappingClassGroupFull_unitInterval (x : I) :
    ¬ Function.Injective
      ((mappingClassOuterAction x).comp (AmbientMappingClassGroup.toMappingClassGroupFull I)) := by
  intro h
  have : Subsingleton (AmbientMappingClassGroup I) := ⟨fun a b ↦ h <| by
    simp only [MonoidHom.comp_apply, mappingClassOuterAction_eq_one]⟩
  have := natCard_ambientMappingClassGroup_unitInterval
  rw [Nat.card_unique] at this
  exact absurd this (by decide)

end TauCeti
