/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Units

/-!
# Membership in `Subgroup.ofUnits`

For a subgroup `S` of the units of a monoid `M`, `S.ofUnits` is the submonoid of the elements of
`M` underlying units in `S`. A unit lies in `S.ofUnits` exactly when it lies in `S`
(`Subgroup.val_mem_ofUnits_iff`); Mathlib states this only when `M` is itself a group
(`Subgroup.val_mem_ofUnits_iff_mem`). Multiplying by an element of `S.ofUnits` preserves membership
in both directions, and so does negation when `-1 ∈ S`. In a group with zero, `S.ofUnits` is also
closed under inverses and division and does not contain `0`.

This is the language in which a subgroup `S` of `Kˣ`, for a field `K`, is compared with the
additive structure of `K`: statements such as `1 - x ∈ S` for `x : K` read `1 - x ∈ S.ofUnits`.
-/

public section

namespace Subgroup

section Monoid

variable {M : Type*} [Monoid M] {S : Subgroup Mˣ} {x y : M}

/-- A unit lies in `S.ofUnits` exactly when it lies in `S`. -/
@[simp]
theorem val_mem_ofUnits_iff (u : Mˣ) : (u : M) ∈ S.ofUnits ↔ u ∈ S :=
  ⟨S.mem_of_mem_val_ofUnits, fun h ↦ S.mem_ofUnits h rfl⟩

/-- Multiplying on the left by an element of `S.ofUnits` preserves membership in `S.ofUnits` in
both directions. -/
theorem mul_mem_ofUnits_iff_left (hx : x ∈ S.ofUnits) : x * y ∈ S.ofUnits ↔ y ∈ S.ofUnits := by
  refine ⟨fun h ↦ ?_, mul_mem hx⟩
  obtain ⟨u, hu, rfl⟩ := S.exists_mem_ofUnits_val_eq hx
  obtain ⟨w, hw, hw'⟩ := S.exists_mem_ofUnits_val_eq h
  refine S.mem_ofUnits (S.mul_mem (S.inv_mem hu) hw) ?_
  rw [Units.val_mul, hw', ← mul_assoc, Units.inv_mul, one_mul]

/-- If `-1 ∈ S`, then `S.ofUnits` is stable under negation. -/
theorem neg_mem_ofUnits_iff [HasDistribNeg M] (hneg : (-1 : Mˣ) ∈ S) :
    -x ∈ S.ofUnits ↔ x ∈ S.ofUnits := by
  rw [← mul_mem_ofUnits_iff_left ((val_mem_ofUnits_iff _).2 hneg)]
  simp

end Monoid

/-- Multiplying on the right by an element of `S.ofUnits` preserves membership in `S.ofUnits` in
both directions. -/
theorem mul_mem_ofUnits_iff_right {M : Type*} [CommMonoid M] {S : Subgroup Mˣ} {x y : M}
    (hy : y ∈ S.ofUnits) : x * y ∈ S.ofUnits ↔ x ∈ S.ofUnits := by
  rw [mul_comm, mul_mem_ofUnits_iff_left hy]

/-- The elements of `S.ofUnits` are units, hence nonzero. -/
theorem ne_zero_of_mem_ofUnits {M₀ : Type*} [MonoidWithZero M₀] [Nontrivial M₀]
    {S : Subgroup M₀ˣ} {x : M₀} (hx : x ∈ S.ofUnits) : x ≠ 0 :=
  (S.isUnit_of_mem_ofUnits hx).ne_zero

section GroupWithZero

variable {G₀ : Type*} [GroupWithZero G₀] {S : Subgroup G₀ˣ} {x y : G₀}

/-- In a group with zero, `S.ofUnits` is closed under inverses. -/
theorem inv_mem_ofUnits (hx : x ∈ S.ofUnits) : x⁻¹ ∈ S.ofUnits := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact S.mem_ofUnits (S.inv_mem hu) (Units.val_inv_eq_inv_val u)

/-- In a group with zero, `S.ofUnits` is closed under division. -/
theorem div_mem_ofUnits (hx : x ∈ S.ofUnits) (hy : y ∈ S.ofUnits) : x / y ∈ S.ofUnits := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (inv_mem_ofUnits hy)

end GroupWithZero

end Subgroup
