/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# Nilpotency of twisted products with trivial action

Let `A` be a group acting trivially on a commutative group `M`. For every factor set
`α : FactorSet A M`, the copy of `M` in the twisted product `TauCeti.FactorSet.Extension α` is the
kernel of the projection to `A` and is central (`TauCeti.FactorSet.range_inl_le_center_iff`). So
the twisted product is a central extension of `A`: when `A` is nilpotent it is nilpotent, of class
at most one more than the class of `A`. In particular it has class at most `2` when `A` is
commutative. Examples are the Heisenberg groups of bilinear maps
(`LinearMap.BilinMap.bilinearFactorSet`), and the extensions of profinite abelian groups by trivial
modules that represent classes of `H²`.

## Main results

* `TauCeti.FactorSet.isNilpotent_extension`: the twisted product of a nilpotent group is nilpotent.
* `TauCeti.FactorSet.nilpotencyClass_extension_le`: its nilpotency class is at most one more than
  that of the quotient group.
* `TauCeti.FactorSet.nilpotencyClass_extension_le_two`: over a commutative group the class is at
  most `2`.
* `TauCeti.FactorSet.top_lowerCentralSeries_extension_eq_bot`: equivalently, for every `n` greater
  than the class of the quotient group the `n`-th term of the lower central series of the twisted
  product is trivial, the form consumed by the universal properties of maximal nilpotent quotients.
-/

public section

namespace TauCeti.FactorSet

variable {A : Type*} {M : Type*} [CommGroup M]

section Nilpotent

variable [Group A] [Group.IsNilpotent A] [MulDistribMulAction A M] (α : FactorSet A M)

/-- **A twisted product of a nilpotent group acting trivially is nilpotent**: it is a central
extension of a nilpotent group. -/
theorem isNilpotent_extension (h : ∀ (g : A) (a : M), g • a = a) :
    Group.IsNilpotent α.Extension :=
  Subgroup.isNilpotent_of_ker_le_center (rightHom α)
    (range_inl_eq_ker_rightHom α ▸ (range_inl_le_center_iff α).2 h)

/-- **The class of a twisted product of a nilpotent group acting trivially** is at most one more
than the class of that group. -/
theorem nilpotencyClass_extension_le (h : ∀ (g : A) (a : M), g • a = a) :
    Group.nilpotencyClass α.Extension ≤ Group.nilpotencyClass A + 1 :=
  Group.nilpotencyClass_le_of_ker_le_center (rightHom α)
    (range_inl_eq_ker_rightHom α ▸ (range_inl_le_center_iff α).2 h)

/-- A twisted product of a nilpotent group `A` acting trivially has trivial `n`-th lower central
term for every `n` greater than the class of `A`, counting from `γ₀ = ⊤`. For commutative `A` this
is every `n ≥ 2`. -/
theorem top_lowerCentralSeries_extension_eq_bot (h : ∀ (g : A) (a : M), g • a = a) {n : ℕ}
    (hn : Group.nilpotencyClass A < n) :
    (⊤ : Subgroup α.Extension).lowerCentralSeries n = ⊥ :=
  have := isNilpotent_extension α h
  Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2
    ((nilpotencyClass_extension_le α h).trans hn)

end Nilpotent

/-- **A twisted product of a commutative group acting trivially has class at most `2`.** -/
theorem nilpotencyClass_extension_le_two [CommGroup A] [MulDistribMulAction A M]
    (α : FactorSet A M) (h : ∀ (g : A) (a : M), g • a = a) :
    Group.nilpotencyClass α.Extension ≤ 2 :=
  (nilpotencyClass_extension_le α h).trans
    (Nat.add_le_add_right CommGroup.nilpotencyClass_le_one 1)

end TauCeti.FactorSet
