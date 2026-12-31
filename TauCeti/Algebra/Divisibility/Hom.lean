/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Hom
public import Mathlib.Algebra.Regular.Basic

import Mathlib.Algebra.Divisibility.Units

/-!
# Divisibility descent and unit reflection along multiplicative homomorphisms

This file records two descent results along multiplicative homomorphisms:

* If `h : A → B` is a monoid homomorphism between commutative monoids, `h ξ` is regular in `B`,
  and divisibility by `ξ` descends along `h` (`h ξ ∣ h a → ξ ∣ a`), then divisibility by every
  power `ξ ^ n` descends along `h` (`h ξ ^ n ∣ h a → ξ ^ n ∣ a`).
* If `f : M →ₙ* N` is a multiplicative homomorphism from a commutative monoid to a monoid that
  reflects divisibility by a left-regular element `x` on divisors of `x`, then `f` reflects
  units among divisors of `x`.

## Main results

* `TauCeti.pow_dvd_of_map_pow_dvd`: power-divisibility descent along a `MonoidHomClass`.
* `IsUnit.of_map_of_dvd_of_isLeftRegular`: unit reflection for divisors of a left-regular
  element `x` when `f x ∣ f y` implies `x ∣ y` for divisors `y` of `x`.

## References

* `TauCeti.pow_dvd_of_map_pow_dvd` is adapted from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
  (`New.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd`).
-/

public section

namespace TauCeti

/-- If `h ξ` is regular and `h ξ ∣ h a → ξ ∣ a`, then `h ξ ^ n ∣ h a → ξ ^ n ∣ a` for all `n`. -/
theorem pow_dvd_of_map_pow_dvd {F A B : Type*} [CommMonoid A] [CommMonoid B] [FunLike F A B]
    [MonoidHomClass F A B] (h : F) {ξ : A} (hreg : IsRegular (h ξ))
    (h1 : ∀ a : A, h ξ ∣ h a → ξ ∣ a) : ∀ {n : ℕ} {a : A}, h ξ ^ n ∣ h a → ξ ^ n ∣ a
  | 0, _, _ => by rw [pow_zero]; exact one_dvd _
  | n + 1, a, hdvd => by
    obtain ⟨b, rfl⟩ := h1 a ((dvd_pow_self (h ξ) (Nat.succ_ne_zero n)).trans hdvd)
    obtain ⟨w, hw⟩ := hdvd
    rw [pow_succ', mul_assoc, map_mul] at hw
    exact pow_succ' ξ n ▸ mul_dvd_mul_left ξ (pow_dvd_of_map_pow_dvd h hreg h1 ⟨w, hreg.left hw⟩)

end TauCeti

/-- If a multiplicative homomorphism `f` reflects divisibility by a left-regular element `x` on
divisors of `x`, then any divisor `a` of `x` whose image `f a` is a unit is itself a unit. -/
theorem IsUnit.of_map_of_dvd_of_isLeftRegular {M N F : Type*} [CommMonoid M] [Monoid N]
    [FunLike F M N] [MulHomClass F M N] {f : F} {x a : M}
    (hdvd : ∀ y, y ∣ x → f x ∣ f y → x ∣ y) (hx : IsLeftRegular x)
    (hax : a ∣ x) (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨b, hab⟩ := hax
  have hxb : x ∣ b := hdvd b ⟨a, hab.trans (mul_comm a b)⟩ <| by
    rw [hab, mul_comm a b, map_mul]
    exact ha.mul_right_dvd.mpr dvd_rfl
  refine isUnit_of_dvd_one (hx.dvd_cancel_left.mp ?_)
  rw [mul_one]
  have hxa : x * a ∣ b * a := mul_dvd_mul_right hxb a
  rwa [mul_comm b a, ← hab] at hxa
