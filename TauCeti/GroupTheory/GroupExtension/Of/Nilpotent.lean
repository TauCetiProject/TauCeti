/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# Twisted products of commutative groups have class at most two

Let `A` be a commutative group acting trivially on a commutative group `M`. For every factor set
`α : FactorSet A M`, the copy of `M` in the twisted product `TauCeti.FactorSet.Extension α` is the
kernel of the projection to `A` and is central (`TauCeti.FactorSet.range_inl_le_center_iff`). So
the twisted product is a central extension of a commutative group, hence nilpotent of class at most
`2`. Examples are the Heisenberg groups of bilinear maps
(`LinearMap.BilinMap.bilinearFactorSet`), and the extensions of profinite abelian groups by trivial
modules that represent classes of `H²`.

## Main results

* `TauCeti.FactorSet.isNilpotent_extension`: the twisted product is nilpotent.
* `TauCeti.FactorSet.nilpotencyClass_extension_le_two`: its nilpotency class is at most `2`.
* `TauCeti.FactorSet.top_lowerCentralSeries_extension_eq_bot`: equivalently, for every `n ≥ 2`
  the `n`-th term of its lower central series is trivial, the form consumed by the universal
  properties of maximal nilpotent quotients.
-/

public section

namespace TauCeti.FactorSet

variable {A : Type*} [CommGroup A] {M : Type*} [CommGroup M] [MulDistribMulAction A M]
  (α : FactorSet A M)

/-- For a trivial action, the kernel of the projection of the twisted product to `A` is central. -/
theorem ker_rightHom_le_center (h : ∀ (g : A) (a : M), g • a = a) :
    (rightHom α).ker ≤ Subgroup.center α.Extension :=
  range_inl_eq_ker_rightHom α ▸ (range_inl_le_center_iff α).2 h

/-- **A twisted product of a commutative group acting trivially is nilpotent**: it is a central
extension of a commutative group. -/
theorem isNilpotent_extension (h : ∀ (g : A) (a : M), g • a = a) :
    Group.IsNilpotent α.Extension :=
  Subgroup.isNilpotent_of_ker_le_center _ (ker_rightHom_le_center α h)

/-- **A twisted product of a commutative group acting trivially has class at most `2`.** -/
theorem nilpotencyClass_extension_le_two (h : ∀ (g : A) (a : M), g • a = a) :
    Group.nilpotencyClass α.Extension ≤ 2 :=
  (Group.nilpotencyClass_le_of_ker_le_center _ (ker_rightHom_le_center α h)).trans
    (Nat.add_le_add_right CommGroup.nilpotencyClass_le_one 1)

/-- A twisted product of a commutative group acting trivially has trivial `n`-th lower central
term for every `n ≥ 2`, counting from `γ₀ = ⊤`. -/
theorem top_lowerCentralSeries_extension_eq_bot (h : ∀ (g : A) (a : M), g • a = a) {n : ℕ}
    (hn : 2 ≤ n) : (⊤ : Subgroup α.Extension).lowerCentralSeries n = ⊥ :=
  have := isNilpotent_extension α h
  Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2
    ((nilpotencyClass_extension_le_two α h).trans hn)

end TauCeti.FactorSet
