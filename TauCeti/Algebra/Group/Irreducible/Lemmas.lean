/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Irreducible.Defs

import Mathlib.Algebra.Divisibility.Units

/-!
# Irreducibility pulled back along divisibility-reflecting maps

Mathlib's `Irreducible.of_map` pulls irreducibility back along a local monoid homomorphism.
When a multiplicative map `f : M →ₙ* N` is not local, reflecting divisibility by a fixed
left-regular element `x` of a commutative monoid `M` already suffices: if `f x` is irreducible,
so is `x`.

## Main results

* `Irreducible.of_map_of_dvd_of_isLeftRegular`: irreducibility of `f x` implies irreducibility of
  a left-regular element `x` when `f x ∣ f y` implies `x ∣ y`.
-/

public section

variable {M N F : Type*} [CommMonoid M] [Monoid N] [FunLike F M N] [MulHomClass F M N]

/-- If a multiplicative homomorphism `f` reflects divisibility by a left-regular element `x`,
then `x` is irreducible whenever `f x` is. Unlike `Irreducible.of_map`, `f` need not be local
or preserve `1`. -/
theorem Irreducible.of_map_of_dvd_of_isLeftRegular {f : F} {x : M}
    (hdvd : ∀ y, f x ∣ f y → x ∣ y) (hx : IsLeftRegular x) (h : Irreducible (f x)) :
    Irreducible x := by
  have key (a b : M) (hab : x = a * b) (ha : IsUnit (f a)) : IsUnit a := by
    obtain ⟨d, hd⟩ := hdvd b <| by
      rw [hab, mul_comm a b, map_mul]
      exact ha.mul_right_dvd.mpr dvd_rfl
    exact IsUnit.of_mul_eq_one d (hx.eq_iff.mp (by rw [mul_left_comm, ← hd, ← hab, mul_one]))
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    have h1 : IsUnit (f 1) :=
      (h.isUnit_or_isUnit (by rw [← map_mul, mul_one])).resolve_left h.not_isUnit
    have hf1 : f 1 = 1 := h1.mul_left_cancel (by rw [← map_mul, mul_one, mul_one])
    exact h.not_isUnit ⟨⟨f u, f ↑u⁻¹, by rw [← map_mul, u.mul_inv, hf1],
      by rw [← map_mul, u.inv_mul, hf1]⟩, rfl⟩
  · rcases h.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
    · exact Or.inl (key a b hab ha)
    · exact Or.inr (key b a (hab.trans (mul_comm a b)) hb)
