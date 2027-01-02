/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Torsion
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.Data.Nat.Cast.Prime

/-!
# Consequences of Cauchy's theorem for the order of a finite group

Let `G` be a finite group and `k` a semiring. The order of every element of `G` divides `#G`,
and by Cauchy's theorem every prime dividing `#G` is the order of some element. So
`#G` is a unit of `k` exactly when the order of every element of `G` is a unit of `k`
(`TauCeti.isUnit_natCard_iff_forall_isUnit_orderOf`). Since natural-number casts are central,
`k` need not be commutative: it can be an endomorphism ring. In a field of characteristic `p`,
`#G` is invertible exactly when `G` has no element of order `p`.

This holds if `G` has enough characters with values in a ring `k`: if every `g ≠ 1` has a
character `χ` such that `χ g - 1` is a unit, then `#G` is a unit, since an element `g` of prime
order `p` gives `χ g ^ p = 1`, so that `p` divides the unit `(χ g - 1) ^ p`.

In the same vein, a prime that does not divide an exponent `n` of a finite group (a number with
`x ^ n = 1` for all `x`) does not divide the order of the group.

The elementwise condition makes sense for infinite groups too, which is how it is used for locally
finite groups: there it controls the orders of all finite subgroups at once.

## Main results

* `TauCeti.isUnit_natCard_iff_forall_isUnit_orderOf` and
  `TauCeti.isUnit_natCard_iff_forall_isUnit_addOrderOf`: the order of a finite group is a unit
  of `k` exactly when every element order is a unit of `k`.
* `TauCeti.isUnit_natCard_of_forall_exists_isUnit_sub_one`: the order of a finite group is a unit
  of `k` if every `g ≠ 1` has a character `χ` with values in `k` such that `χ g - 1` is a unit.
* `TauCeti.isUnit_natCard_of_isUnit_exponent` and `IsUnit.natCard_of_addMonoidExponent`: the
  cardinality of a finite monoid is a unit of `k` if its exponent is a unit of `k`.
* `Subgroup.natCast_orderOf_ne_zero`, and its additive counterpart: if the order of a subgroup is
  nonzero in a semiring, then so is the order of each of its elements.
* `Group.not_dvd_natCard_of_pow_eq_one` and `AddGroup.not_dvd_natCard_of_nsmul_eq_zero`: a prime
  not dividing an exponent `n` of a finite group does not divide its order.
-/

public section

namespace TauCeti

/-- **The order of a finite group is invertible exactly when the orders of its elements are.** For
a finite group `G` and a semiring `k`, `#G` is a unit of `k` exactly when the order of every
element of `G` is a unit of `k`. -/
@[to_additive (dont_translate := k) isUnit_natCard_iff_forall_isUnit_addOrderOf
  /-- The order of a finite additive group `G` is a unit of a semiring `k` exactly when the
  additive order of every element of `G` is a unit of `k`. -/]
theorem isUnit_natCard_iff_forall_isUnit_orderOf {G k : Type*} [Group G] [Finite G] [Semiring k] :
    IsUnit (Nat.card G : k) ↔ ∀ g : G, IsUnit (orderOf g : k) := by
  refine ⟨fun h g ↦ h.natCast_of_dvd (orderOf_dvd_natCard g), fun h ↦ ?_⟩
  refine isUnit_natCast_of_forall_prime_dvd Nat.card_pos.ne' fun p hp hpd ↦ ?_
  have := Fact.mk hp
  obtain ⟨g, rfl⟩ := exists_prime_orderOf_dvd_card' p hpd
  exact h g

/-- **The order of a finite group with enough characters is invertible.** If for every `g ≠ 1` in a
finite group `G` there is a character `χ` with values in a ring `k` such that `χ g - 1` is a unit,
then `#G` is a unit of `k`. -/
theorem isUnit_natCard_of_forall_exists_isUnit_sub_one {G k : Type*} [Group G] [Finite G] [Ring k]
    (h : ∀ g : G, g ≠ 1 → ∃ χ : G →* k, IsUnit (χ g - 1)) : IsUnit (Nat.card G : k) := by
  refine isUnit_natCast_of_forall_prime_dvd Nat.card_pos.ne' fun p hp hpd ↦ ?_
  have := Fact.mk hp
  obtain ⟨g, rfl⟩ := exists_prime_orderOf_dvd_card' p hpd
  obtain ⟨χ, hχ⟩ := h g fun hg ↦ hp.ne_one (orderOf_eq_one_iff.2 hg)
  -- The order of `g` divides the unit `(χ g - 1) ^ orderOf g`.
  obtain ⟨c, hc⟩ := hp.dvd_sub_one_pow_of_pow_eq_one (k := 1) (x := χ g) (by
    rw [pow_one, ← map_pow, pow_orderOf_eq_one, map_one])
  exact ((Nat.cast_commute _ c).isUnit_mul_iff.1 (hc ▸ hχ.pow _)).1

/-- **The cardinality of a finite monoid is invertible when its exponent is.** If the exponent of
a finite monoid `G` is a unit of a semiring `k`, then so is `#G`. Unless `k` is trivial, the
exponent must be nonzero, so every element of `G` has finite order and `G` is a group. -/
@[to_additive (dont_translate := k) _root_.IsUnit.natCard_of_addMonoidExponent
  /-- If the exponent of a finite additive monoid `G` is a unit of a semiring `k`, then so is
  the cardinality of `G`. -/]
theorem isUnit_natCard_of_isUnit_exponent {G k : Type*} [Monoid G] [Finite G] [Semiring k]
    (h : IsUnit (Monoid.exponent G : k)) : IsUnit (Nat.card G : k) := by
  by_cases he : Monoid.exponent G = 0
  · exact h.natCast_of_dvd (by simp [he])
  have hG := Monoid.exponent_ne_zero.mp he
  let : Group G := IsMulTorsion.group fun _ ↦ hG.isOfFinOrder
  exact isUnit_natCard_iff_forall_isUnit_orderOf.2 fun g ↦
    h.natCast_of_dvd (Monoid.order_dvd_exponent g)

/-- If the order of a subgroup is nonzero in a semiring, then so is the order of each of its
elements. -/
@[to_additive /-- If the order of an additive subgroup is nonzero in a semiring, then so is the
additive order of each of its elements. -/]
theorem _root_.Subgroup.natCast_orderOf_ne_zero {G A : Type*} [Group G] [Semiring A]
    (H : Subgroup G) {g : G} (hg : g ∈ H) (hH : (Nat.card H : A) ≠ 0) : (orderOf g : A) ≠ 0 :=
  ne_zero_of_dvd_ne_zero hH (Nat.cast_dvd_cast (H.orderOf_dvd_natCard hg))

/-- **A prime not dividing the exponent does not divide the order.** If a finite group `G` is
killed by `n` and the prime `p` does not divide `n`, then `p` does not divide `#G` (Cauchy). -/
@[to_additive]
theorem _root_.Group.not_dvd_natCard_of_pow_eq_one {G : Type*} [Group G] [Finite G] {p n : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n) (hG : ∀ x : G, x ^ n = 1) : ¬ p ∣ Nat.card G := fun h ↦ by
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
  exact hpn (hx ▸ orderOf_dvd_of_pow_eq_one (hG x))

end TauCeti
