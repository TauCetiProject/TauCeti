/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
-- `Nat.card` and `Uncountable` occur in the statements below.
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Units in monoids and groups with zero

Elementary facts about the units of a monoid or group with zero.

A monoid with zero with two elements has a trivial unit group: `0` is not a unit, leaving at most
one nonzero element. This is why a field with two elements has no pair of distinct units, hence
none of the invariants indexed by such a pair.

In a group with zero, the units are exactly the nonzero elements, so deleting zero from an infinite
or uncountable group with zero leaves infinitely or uncountably many units.

## Main results

* `TauCeti.subsingleton_units_of_natCard_eq_two`: a monoid with zero with two elements has a
  trivial unit group.
* `TauCeti.instInfiniteUnits`: the units of an infinite group with zero are infinite.
* `TauCeti.instUncountableUnits`: the units of an uncountable group with zero are uncountable.
* `Units.range_val_eq_compl_zero`: the values of the units of a group with zero are exactly its
  nonzero elements.
-/

public section

namespace TauCeti

/-- **A monoid with zero with two elements has a trivial unit group.** Its single nonzero element
is the only possible value of a unit. -/
theorem subsingleton_units_of_natCard_eq_two {M : Type*} [MonoidWithZero M]
    (h : Nat.card M = 2) : Subsingleton Mˣ := by
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 h
  have : Nontrivial M := ⟨x, y, hxy⟩
  obtain ⟨z, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : M)).1 h
  exact ⟨fun u v ↦ Units.ext ((huniq u u.ne_zero).trans (huniq v v.ne_zero).symm)⟩

/-- The units of an infinite group with zero form an infinite group. -/
instance instInfiniteUnits {G₀ : Type*} [GroupWithZero G₀] [Infinite G₀] : Infinite G₀ˣ :=
  unitsEquivNeZero.infinite_iff.mpr (Set.finite_singleton (0 : G₀)).infinite_compl.to_subtype

/-- Removing zero from an uncountable group with zero leaves uncountably many units. -/
instance instUncountableUnits {G₀ : Type*} [GroupWithZero G₀] [Uncountable G₀] :
    Uncountable G₀ˣ := by
  classical
  exact unitsEquivNeZero.uncountable_iff.mpr
    (Option.uncountable_iff.mp ((Equiv.optionSubtypeNe (0 : G₀)).uncountable_iff.mpr ‹_›))

end TauCeti

namespace Units

/-- The units of a group with zero are exactly its nonzero elements. -/
@[simp]
theorem range_val_eq_compl_zero {G₀ : Type*} [GroupWithZero G₀] :
    Set.range (Units.val : G₀ˣ → G₀) = {0}ᶜ := by
  ext
  simp [← isUnit_iff_ne_zero, IsUnit]

end Units
