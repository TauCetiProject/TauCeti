/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Prod

/-!
# The product map onto the supremum of two subgroups

In a commutative group, the supremum `H ⊔ K` of two subgroups consists of the products `h * k`
with `h ∈ H` and `k ∈ K`. So the multiplication map `(h, k) ↦ h * k` is a surjective
homomorphism `H × K →* H ⊔ K` (`Subgroup.mulSup`), and in particular `H ⊔ K` is finite when `H`
and `K` are. All statements carry `@[to_additive]` for additive subgroups.

## Main definitions

* `Subgroup.mulSup`: the product map `H × K →* H ⊔ K`, `(h, k) ↦ h * k`.

## Main results

* `Subgroup.mulSup_surjective`: the product map onto `H ⊔ K` is surjective.
* `Subgroup.finite_sup`: the supremum of two finite subgroups of a commutative group is finite.
-/

public section

namespace Subgroup

variable {G : Type*} [CommGroup G]

/-- The product map `H × K →* H ⊔ K`, `(h, k) ↦ h * k`, of two subgroups of a commutative
group. -/
@[to_additive /-- The sum map `H × K →+ H ⊔ K`, `(h, k) ↦ h + k`, of two additive subgroups of a
commutative additive group. -/]
def mulSup (H K : Subgroup G) : H × K →* ↥(H ⊔ K) :=
  (H.subtype.coprod K.subtype).codRestrict _ fun p ↦ mul_mem_sup p.1.property p.2.property

/-- The product map onto `H ⊔ K` multiplies the two components. -/
@[to_additive (attr := simp) /-- The sum map onto `H ⊔ K` adds the two components. -/]
theorem coe_mulSup (H K : Subgroup G) (p : H × K) : (mulSup H K p : G) = p.1 * p.2 :=
  (rfl)

/-- In a commutative group, every element of `H ⊔ K` is a product of an element of `H` and an
element of `K`. -/
@[to_additive /-- In a commutative additive group, every element of `H ⊔ K` is a sum of an element
of `H` and an element of `K`. -/]
theorem mulSup_surjective (H K : Subgroup G) : Function.Surjective (mulSup H K) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hx
  exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩

/-- The supremum of two finite subgroups of a commutative group is finite. -/
@[to_additive /-- The supremum of two finite additive subgroups of a commutative additive group is
finite. -/]
instance finite_sup (H K : Subgroup G) [Finite H] [Finite K] : Finite ↥(H ⊔ K) :=
  .of_surjective _ (mulSup_surjective H K)

end Subgroup
