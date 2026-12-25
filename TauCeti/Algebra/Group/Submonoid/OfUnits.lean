/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Units

/-!
# Membership in `Subgroup.ofUnits`

For a subgroup `S` of the units of a monoid `M`, `S.ofUnits` is the submonoid of the elements of
`M` underlying units in `S`. A unit lies in `S.ofUnits` exactly when it lies in `S`
(`Subgroup.val_mem_ofUnits_iff`); Mathlib states this only when `M` is itself a group
(`Subgroup.val_mem_ofUnits_iff_mem`). Multiplying by an element of `S.ofUnits` preserves membership
in both directions, and so does negation when `-1 ∈ S`. In a division monoid, `S.ofUnits` is also
closed under inverses and division; in a nontrivial monoid with zero, it does not contain `0`.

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
theorem mul_mem_ofUnits_cancel_left (hx : x ∈ S.ofUnits) : x * y ∈ S.ofUnits ↔ y ∈ S.ofUnits := by
  refine ⟨fun h ↦ ?_, mul_mem hx⟩
  obtain ⟨u, hu, rfl⟩ := S.exists_mem_ofUnits_val_eq hx
  obtain ⟨w, hw, hw'⟩ := S.exists_mem_ofUnits_val_eq h
  refine S.mem_ofUnits (S.mul_mem (S.inv_mem hu) hw) ?_
  rw [Units.val_mul, hw', ← mul_assoc, Units.inv_mul, one_mul]

/-- Multiplying on the right by an element of `S.ofUnits` preserves membership in `S.ofUnits` in
both directions. -/
theorem mul_mem_ofUnits_cancel_right (hy : y ∈ S.ofUnits) : x * y ∈ S.ofUnits ↔ x ∈ S.ofUnits := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_mem h hy⟩
  obtain ⟨u, hu, rfl⟩ := S.exists_mem_ofUnits_val_eq hy
  obtain ⟨w, hw, hw'⟩ := S.exists_mem_ofUnits_val_eq h
  refine S.mem_ofUnits (S.mul_mem hw (S.inv_mem hu)) ?_
  rw [Units.val_mul, hw', mul_assoc, Units.mul_inv, mul_one]

/-- If `-1 ∈ S`, then `S.ofUnits` is stable under negation. -/
theorem neg_mem_ofUnits_iff [HasDistribNeg M] (hneg : (-1 : Mˣ) ∈ S) :
    -x ∈ S.ofUnits ↔ x ∈ S.ofUnits := by
  rw [← mul_mem_ofUnits_cancel_left ((val_mem_ofUnits_iff _).2 hneg)]
  simp

end Monoid

section DivisionMonoid

variable {M : Type*} [DivisionMonoid M] {S : Subgroup Mˣ} {x y : M}

/-- In a division monoid, `S.ofUnits` is closed under inverses. -/
theorem inv_mem_ofUnits (hx : x ∈ S.ofUnits) : x⁻¹ ∈ S.ofUnits := by
  obtain ⟨u, hu, rfl⟩ := S.exists_mem_ofUnits_val_eq hx
  exact S.mem_ofUnits (S.inv_mem hu) (Units.val_inv_eq_inv_val u)

/-- In a division monoid, `S.ofUnits` contains an element exactly when it contains its inverse. -/
@[simp]
theorem inv_mem_ofUnits_iff : x⁻¹ ∈ S.ofUnits ↔ x ∈ S.ofUnits :=
  ⟨fun h ↦ inv_inv x ▸ inv_mem_ofUnits h, inv_mem_ofUnits⟩

/-- In a division monoid, `S.ofUnits` is closed under division. -/
theorem div_mem_ofUnits (hx : x ∈ S.ofUnits) (hy : y ∈ S.ofUnits) : x / y ∈ S.ofUnits := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (inv_mem_ofUnits hy)

end DivisionMonoid

section MonoidWithZero

variable {M₀ : Type*} [MonoidWithZero M₀] [Nontrivial M₀] {S : Subgroup M₀ˣ} {x : M₀}

/-- The elements of `S.ofUnits` are units, hence nonzero. -/
theorem ne_zero_of_mem_ofUnits (hx : x ∈ S.ofUnits) : x ≠ 0 :=
  (S.isUnit_of_mem_ofUnits hx).ne_zero

/-- `0` is not a unit, so it does not lie in `S.ofUnits`. -/
@[simp]
theorem zero_notMem_ofUnits : (0 : M₀) ∉ S.ofUnits :=
  fun h ↦ ne_zero_of_mem_ofUnits h rfl

end MonoidWithZero

/-- Two cosets `S c₁` and `S c₂` that share an element `w` coincide: if `w / c₁` and `w / c₂` lie in
`S`, then so does `c₁ / c₂`. -/
theorem div_mem_ofUnits_of_div_mem_of_div_mem {G₀ : Type*} [GroupWithZero G₀] {S : Subgroup G₀ˣ}
    {w c₁ c₂ : G₀} (h₁ : w / c₁ ∈ S.ofUnits) (h₂ : w / c₂ ∈ S.ofUnits) : c₁ / c₂ ∈ S.ofUnits := by
  have hw : w ≠ 0 := by rintro rfl; simp at h₁
  have h := mul_mem (inv_mem_ofUnits h₁) h₂
  rwa [inv_div, div_mul_div_cancel₀ hw] at h

/-- If `-1 ∈ S`, then `S` contains a nonzero `x` as soon as it contains both `1 - x` and `1 - x⁻¹`,
since `1 - x⁻¹ = -(1 - x) * x⁻¹`. -/
theorem mem_ofUnits_of_one_sub_mem_of_one_sub_inv_mem {K : Type*} [DivisionRing K] {S : Subgroup Kˣ}
    (hneg : (-1 : Kˣ) ∈ S) {x : K} (hx : x ≠ 0) (h : 1 - x ∈ S.ofUnits)
    (h' : 1 - x⁻¹ ∈ S.ofUnits) : x ∈ S.ofUnits := by
  rw [← inv_mem_ofUnits_iff, ← mul_mem_ofUnits_cancel_left ((neg_mem_ofUnits_iff hneg).2 h)]
  rwa [neg_sub, sub_mul, mul_inv_cancel₀ hx, one_mul]

end Subgroup
