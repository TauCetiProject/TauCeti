/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Elements of finite order and `ZMod n`

An element `g` of an additive monoid with `n • g = 0` has order dividing `n`. Its order is
exactly `n` as soon as some homomorphism to `ZMod n` sends `g` to `1`, because the order of the
image of `g` divides the order of `g`. For a group given by a presentation, such a homomorphism
is a table of values in `ZMod n` that satisfies the relations, so this gives lower bounds for the
orders of its elements.

An element `p` of order `n` generates a copy of `ZMod n`: `k ↦ k • p` identifies `ZMod n` with the
subgroup `zmultiples p`. For elements of infinite order the counterpart is
`TauCeti.intEquivZMultiples`.

## Main results

* `TauCeti.addOrderOf_eq_of_map_eq_one`: an element killed by `n` that some homomorphism sends to
  `1 : ZMod n` has order `n`.
* `TauCeti.zmodEquivZMultiples`: `ZMod n ≃+ zmultiples p` for an element `p` of order `n`, sending
  `1` to `p`.
* `Subgroup.zpowers_eq_zpowers_iff_exists_units`: for `x ^ n = 1` with `n ≠ 0`, the generators of
  the subgroup of powers of `x` are the powers of `x` by the units of `ZMod n`. The additive form is
  `AddSubgroup.zmultiples_eq_zmultiples_iff_exists_units`.
-/

public section

namespace TauCeti

/-- An element `g` with `n • g = 0` that some homomorphism `φ` to `ZMod n` sends to `1` has order
`n`. -/
theorem addOrderOf_eq_of_map_eq_one {G : Type*} [AddMonoid G] {g : G} {n : ℕ} (hn : n • g = 0)
    (φ : G →+ ZMod n) (hφ : φ g = 1) : addOrderOf g = n :=
  Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hn)
    (ZMod.addOrderOf_one n ▸ hφ ▸ addOrderOf_map_dvd φ g)

/-- An element `p` of order `n` generates a copy of `ZMod n`: `k ↦ k • p` identifies `ZMod n` with
`zmultiples p`. -/
noncomputable def zmodEquivZMultiples {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) : ZMod n ≃+ AddSubgroup.zmultiples p :=
  zmodAddEquivOfGenerator (g := ⟨p, AddSubgroup.mem_zmultiples p⟩)
    (fun z ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 z.property
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, Subtype.ext (by simpa using hk)⟩)
    (by rw [Nat.card_zmultiples, hp])

@[simp]
theorem coe_zmodEquivZMultiples_apply_one {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) : (zmodEquivZMultiples hp 1 : G) = p := by
  rw [zmodEquivZMultiples, zmodAddEquivOfGenerator_apply_one]

/-- `zmodEquivZMultiples hp` sends the class of an integer `k` to `k • p`. -/
@[simp]
theorem coe_zmodEquivZMultiples_intCast {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) (k : ℤ) : (zmodEquivZMultiples hp k : G) = k • p := by
  rw [zmodEquivZMultiples, zmodAddEquivOfGenerator_apply_intCast, AddSubgroup.coe_zsmul]

/-- `zmodEquivZMultiples hp` sends the class of a natural number `k` to `k • p`. -/
@[simp]
theorem coe_zmodEquivZMultiples_natCast {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) (k : ℕ) : (zmodEquivZMultiples hp k : G) = k • p := by
  simpa using coe_zmodEquivZMultiples_intCast hp k

/-- The inverse of `zmodEquivZMultiples hp` sends `k • p` to the class of `k`. -/
@[simp]
theorem zmodEquivZMultiples_symm_mk_zsmul {G : Type*} [AddGroup G] {p : G} {n : ℕ}
    (hp : addOrderOf p = n) (k : ℤ) :
    (zmodEquivZMultiples hp).symm ⟨k • p, AddSubgroup.zsmul_mem_zmultiples p k⟩ = k :=
  (zmodEquivZMultiples hp).symm_apply_eq.2 (Subtype.ext (by simp))

end TauCeti

/-- Let `x` be an element of a group with `x ^ n = 1`, where `n ≠ 0`. The elements generating the
same subgroup as `x` are the powers of `x` by the units of `ZMod n`. Here `n` need not be the order
of `x`. -/
@[to_additive AddSubgroup.zmultiples_eq_zmultiples_iff_exists_units
/-- Let `x` be an element of an additive group with `n • x = 0`, where `n ≠ 0`. The
elements generating the same subgroup as `x` are the multiples of `x` by the units of `ZMod n`. Here
`n` need not be the order of `x`. -/]
theorem Subgroup.zpowers_eq_zpowers_iff_exists_units {G : Type*} [Group G] {n : ℕ} [NeZero n]
    {x y : G} (hx : x ^ n = 1) :
    zpowers y = zpowers x ↔ ∃ a : (ZMod n)ˣ, y = x ^ (a.val.cast : ℤ) := by
  have hn : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
  have key (k : ℤ) : zpowers (x ^ k) = zpowers x ↔ IsUnit (k : ZMod (orderOf x)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    simpa using Subgroup.zpowers_eq_zpowers_iff' x k 1
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : y ∈ zpowers x := h ▸ mem_zpowers y
    obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hn ((key k).1 h).unit
    refine ⟨a, zpow_eq_zpow_iff_modEq.2 <| (ZMod.intCast_eq_intCast_iff _ _ _).1 ?_⟩
    rw [ZMod.intCast_cast, ← ZMod.unitsMap_val hn, ha, IsUnit.unit_spec]
  · rintro ⟨a, rfl⟩
    rw [key, ZMod.intCast_cast]
    exact ZMod.isUnit_cast_of_dvd hn a
