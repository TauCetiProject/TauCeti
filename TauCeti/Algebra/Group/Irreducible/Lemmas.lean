/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Irreducible.Defs

import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Commute.Units
import TauCeti.Algebra.Divisibility.Hom

/-!
# Irreducibility pulled back along divisibility-reflecting maps

Mathlib's `Irreducible.of_map` pulls irreducibility back along a local monoid homomorphism.
When a multiplicative map `f : M →ₙ* N` is not local, reflecting divisibility by a fixed
left-regular element `x` of a commutative monoid `M` on divisors of `x` already suffices:
if `f x` is irreducible, so is `x`.

## Main results

* `Irreducible.of_map_of_dvd_of_isLeftRegular`: irreducibility of `f x` implies irreducibility of
  a left-regular element `x` when `f x ∣ f y` implies `x ∣ y` for divisors `y` of `x`.
-/

public section

variable {M N F : Type*} [CommMonoid M] [Monoid N] [FunLike F M N] [MulHomClass F M N]

/-- If a multiplicative homomorphism `f` reflects divisibility by a left-regular element `x` on
divisors of `x`, then `x` is irreducible whenever `f x` is. Unlike `Irreducible.of_map`, `f` need
not be local; multiplicativity suffices as a map hypothesis because `Irreducible (f x)`
automatically forces `f 1 = 1`. -/
theorem Irreducible.of_map_of_dvd_of_isLeftRegular {f : F} {x : M}
    (hdvd : ∀ y, y ∣ x → f x ∣ f y → x ∣ y) (hx : IsLeftRegular x) (h : Irreducible (f x)) :
    Irreducible x := by
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    have h1 : IsUnit (f 1) :=
      (h.isUnit_or_isUnit (by rw [← map_mul, mul_one])).resolve_left h.not_isUnit
    exact h.not_isUnit
      ((((Commute.all (↑u : M) ↑u⁻¹).map f).isUnit_mul_iff.mp
        (by rw [← map_mul, u.mul_inv]; exact h1)).1)
  · exact (h.isUnit_or_isUnit (by rw [hab, map_mul])).imp
      (fun ha ↦ ha.of_map_of_dvd_of_isLeftRegular hdvd hx ⟨b, hab⟩)
      (fun hb ↦ hb.of_map_of_dvd_of_isLeftRegular hdvd hx ⟨a, hab.trans (mul_comm a b)⟩)
