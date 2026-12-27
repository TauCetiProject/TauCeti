/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Lattice
public import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# Products of subgroups and sets, and sets invariant under a subgroup

For a subgroup `H` and a subset `s` of a group, the pointwise product `H * s` is the union of the
translates of `s` by the elements of `H`.

* `Subgroup.coe_mul_eq_iUnion_smul`: the product as a union of translates indexed by `H`.
* `Subgroup.mem_coe_mul_iff`: in a commutative group, `x ∈ H * s` exactly when `x / h ∈ s` for some
  `h ∈ H`.
* `Subgroup.preimage_mul_right_eq`: a set which is mapped into itself by the right translations by
  the elements of `H` is its own preimage under each of them.

All have additive versions, for example for the set `Λ + K` of translates of `K` by a group `Λ` of
periods, and for sets invariant under `Λ`.
-/

public section

open Set
open scoped Pointwise

namespace Subgroup

/-- The product of a subgroup and a set is the union of the translates of the set by the elements of
the subgroup. -/
@[to_additive /-- The sum of an additive subgroup and a set is the union of the translates of the
set by the elements of the subgroup. -/]
theorem coe_mul_eq_iUnion_smul {G : Type*} [Group G] (H : Subgroup G) (s : Set G) :
    (H : Set G) * s = ⋃ h : H, h • s := by
  ext x
  simp [mem_mul, mem_smul_set, Subgroup.smul_def]

/-- An element of a commutative group is in the product of a subgroup and a set exactly when its
quotient by some element of the subgroup is in the set. -/
@[to_additive /-- An element of a commutative additive group is in the sum of a subgroup and a set
exactly when its difference with some element of the subgroup is in the set. -/]
theorem mem_coe_mul_iff {G : Type*} [CommGroup G] {H : Subgroup G} {s : Set G} {x : G} :
    x ∈ (H : Set G) * s ↔ ∃ h ∈ H, x / h ∈ s := by
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, by simpa using hk⟩
  · rintro ⟨h, hh, hk⟩
    exact ⟨h, hh, _, hk, by simp⟩

/-- A set which is mapped into itself by the right translations by the elements of a subgroup is its
own preimage under each of them. -/
@[to_additive /-- A set which is mapped into itself by the right translations by the elements of an
additive subgroup is its own preimage under each of them. -/]
theorem preimage_mul_right_eq {G : Type*} [Group G] {H : Subgroup G} {s : Set G}
    (hs : ∀ h ∈ H, ∀ x ∈ s, x * h ∈ s) {h : G} (hh : h ∈ H) : (· * h) ⁻¹' s = s := by
  ext x
  exact ⟨fun hx ↦ by simpa using hs h⁻¹ (H.inv_mem hh) _ hx, hs h hh x⟩

end Subgroup
