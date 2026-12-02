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
(`TauCeti.mappingClassOuterAction_unitInterval_eq_one`), while the flip `t ↦ 1 - t` is not
ambient isotopic to the identity, so `Mod^±(I)` has two elements
(`TauCeti.natCard_ambientMappingClassGroup_unitInterval`). Hence `Ψ_x` is not injective on
`Mod^±(I)` (`TauCeti.not_injective_mappingClassOuterAction_comp_unitInterval`).

## Main results

* `TauCeti.OuterAut.instSubsingleton`: the outer automorphism group of a trivial group is trivial.
* `TauCeti.mappingClassOuterAction_unitInterval_eq_one`: every mapping class of `I` acts trivially
  on `π₁(I, x)` up to inner automorphisms.
* `TauCeti.not_injective_mappingClassOuterAction_comp_unitInterval`: `Ψ_x` is not injective on
  the ambient mapping classes of `I`.
-/

public section

open unitInterval

namespace TauCeti

/-- The outer automorphism group of a trivial group is trivial. -/
instance OuterAut.instSubsingleton {G : Type*} [Group G] [Subsingleton G] :
    Subsingleton (OuterAut G) where
  allEq a b := by
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    exact congrArg _ (MulEquiv.ext fun _ ↦ Subsingleton.elim _ _)

variable (x : I)

/-- Every mapping class of the unit interval acts trivially on `π₁(I, x)` up to inner
automorphisms, since `I` is simply connected. -/
theorem mappingClassOuterAction_unitInterval_eq_one (a : MappingClassGroupFull I) :
    mappingClassOuterAction x a = 1 :=
  Subsingleton.elim _ _

/-- **`Ψ_x` is not injective on `Mod^±(I)`.** The outer action of ambient mapping classes of the
unit interval, through ordinary isotopy classes, is trivial, while the flip represents a
nontrivial ambient mapping class. -/
theorem not_injective_mappingClassOuterAction_comp_unitInterval :
    ¬ Function.Injective
      ((mappingClassOuterAction x).comp (AmbientMappingClassGroup.toMappingClassGroupFull I)) := by
  intro h
  have : Subsingleton (AmbientMappingClassGroup I) :=
    ⟨fun a b ↦ h (Subsingleton.elim (α := OuterAut (FundamentalGroup I x)) _ _)⟩
  have := natCard_ambientMappingClassGroup_unitInterval
  rw [Nat.card_unique] at this
  exact absurd this (by decide)

end TauCeti
