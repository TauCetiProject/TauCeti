/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.GroupTheory.Exponent

/-!
# Consequences of Cauchy's theorem for the order of a finite group

Let `G` be a finite group and `k` a commutative semiring. The order of every element of `G`
divides `#G`, and by Cauchy's theorem every prime dividing `#G` is the order of some element. So
`#G` is a unit of `k` exactly when the order of every element of `G` is a unit of `k`
(`TauCeti.isUnit_natCard_iff_forall_isUnit_orderOf`). For instance `#G` is invertible in a field
of characteristic `p` exactly when `G` has no element of order `p`.

In the same vein, a prime that does not divide an exponent `n` of a finite group (a number with
`x ^ n = 1` for all `x`) does not divide the order of the group.

The condition that the order of a subgroup is nonzero in `k` passes to the orders of its elements.
It holds for the range of a trivial homomorphism, which has order `1`.

The elementwise condition makes sense for infinite groups too, which is how it is used for locally
finite groups: there it controls the orders of all finite subgroups at once.

## Main results

* `TauCeti.isUnit_natCard_iff_forall_isUnit_orderOf`: `#G` is a unit of `k` exactly when the
  order of every element of `G` is.
* `TauCeti.isUnit_natCard_of_isUnit_exponent`: `#G` is a unit of `k` if the exponent of `G` is.
* `Subgroup.natCast_orderOf_ne_zero`, and its additive counterpart: if the order of a subgroup is
  nonzero in a semiring, then so is the order of each of its elements.
* `MonoidHom.neZero_natCard_range_of_eq_one`: the order of the range of a trivial homomorphism is
  nonzero wherever `1 ≠ 0`.
* `Group.not_dvd_natCard_of_pow_eq_one` and `AddGroup.not_dvd_natCard_of_nsmul_eq_zero`: a prime
  not dividing an exponent `n` of a finite group does not divide its order.
-/

public section

namespace TauCeti

/-- **The order of a finite group is invertible exactly when the orders of its elements are.** For
a finite group `G` and a commutative semiring `k`, `#G` is a unit of `k` exactly when the order of
every element of `G` is a unit of `k`. -/
theorem isUnit_natCard_iff_forall_isUnit_orderOf {G k : Type*} [Group G] [Finite G]
    [CommSemiring k] :
    IsUnit (Nat.card G : k) ↔ ∀ g : G, IsUnit (orderOf g : k) := by
  refine ⟨fun h g ↦ isUnit_of_dvd_unit (Nat.cast_dvd_cast (orderOf_dvd_natCard g)) h, fun h ↦ ?_⟩
  -- every divisor of `#G` is a unit: its prime factors are orders of elements, by Cauchy
  suffices ∀ n, n ∣ Nat.card G → IsUnit (n : k) from this _ dvd_rfl
  intro n
  induction n using induction_on_primes with
  | zero => exact fun hn ↦ absurd (Nat.eq_zero_of_zero_dvd hn) Nat.card_pos.ne'
  | one => exact fun _ ↦ by simp
  | prime_mul p a hp ih =>
    intro hn
    have := Fact.mk hp
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (dvd_of_mul_right_dvd hn)
    rw [Nat.cast_mul]
    exact (hg ▸ h g).mul (ih (dvd_of_mul_left_dvd hn))

/-- **The order of a finite group is invertible when its exponent is.** For a finite group `G` and
a commutative semiring `k`, if the exponent of `G` is a unit of `k`, then so is `#G`: the order of
every element of `G` divides the exponent. -/
theorem isUnit_natCard_of_isUnit_exponent {G k : Type*} [Group G] [Finite G] [CommSemiring k]
    (h : IsUnit (Monoid.exponent G : k)) : IsUnit (Nat.card G : k) :=
  isUnit_natCard_iff_forall_isUnit_orderOf.2 fun g ↦
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Monoid.order_dvd_exponent g)) h

/-- If the order of a subgroup is nonzero in a semiring, then so is the order of each of its
elements. -/
@[to_additive /-- If the order of an additive subgroup is nonzero in a semiring, then so is the
additive order of each of its elements. -/]
theorem _root_.Subgroup.natCast_orderOf_ne_zero {G A : Type*} [Group G] [Semiring A]
    (H : Subgroup G) {g : G} (hg : g ∈ H) (hH : (Nat.card H : A) ≠ 0) : (orderOf g : A) ≠ 0 :=
  ne_zero_of_dvd_ne_zero hH (Nat.cast_dvd_cast (H.orderOf_dvd_natCard hg))

/-- The range of the trivial homomorphism has order `1`, which is nonzero in every `R` with
`1 ≠ 0`. -/
theorem _root_.MonoidHom.neZero_natCard_range_of_eq_one {G H R : Type*} [Group G] [Group H]
    [AddMonoidWithOne R] [NeZero (1 : R)] {f : G →* H} (hf : f = 1) :
    NeZero (Nat.card f.range : R) :=
  ⟨by simp [hf, MonoidHom.range_one]⟩

/-- **A prime not dividing the exponent does not divide the order.** If a finite group `G` is
killed by `n` and the prime `p` does not divide `n`, then `p` does not divide `#G` (Cauchy). -/
@[to_additive]
theorem _root_.Group.not_dvd_natCard_of_pow_eq_one {G : Type*} [Group G] [Finite G] {p n : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n) (hG : ∀ x : G, x ^ n = 1) : ¬ p ∣ Nat.card G := fun h ↦ by
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
  exact hpn (hx ▸ orderOf_dvd_of_pow_eq_one (hG x))

end TauCeti
