/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Regular.Basic

/-!
# Regular elements and divisibility

In a commutative semigroup, every divisor of a left-regular element is left-regular. In a
commutative monoid, a left-regular element is associated to every element that divides it and is
divisible by it. A homomorphism which reflects divisibility by `a` reflects divisibility by the
powers of `a`, if the image of `a` is left-regular.
-/

public section

/-- Any divisor of a left-regular element in a commutative semigroup is left-regular. -/
theorem IsLeftRegular.of_dvd {M : Type*} [CommSemigroup M] {f g : M}
    (hf : IsLeftRegular f) (hg : g ∣ f) : IsLeftRegular g := by
  obtain ⟨c, rfl⟩ := hg
  rw [mul_comm] at hf
  exact hf.of_mul

/-- In a commutative monoid, a left-regular element `a` and an element `b` that divide each other
are associated. In particular two generators of a principal ideal are associated if one of them is a
nonzerodivisor. -/
theorem IsLeftRegular.associated_of_dvd_dvd {M : Type*} [CommMonoid M] {a b : M}
    (ha : IsLeftRegular a) (hab : a ∣ b) (hba : b ∣ a) : Associated a b := by
  obtain ⟨c, rfl⟩ := hab
  obtain ⟨d, hd⟩ := hba
  exact associated_mul_unit_right a c (.of_mul_eq_one d (ha (by simp [← mul_assoc, ← hd])))

/-- Let `f` be a monoid homomorphism such that `f a` is left-regular. If `f` reflects divisibility
by `a`, it reflects divisibility by the powers of `a`. -/
theorem IsLeftRegular.pow_dvd_of_pow_dvd_map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] {f : F} {a : M} (ha : IsLeftRegular (f a))
    (hf : ∀ x, f a ∣ f x → a ∣ x) {k : ℕ} {x : M} (hx : f a ^ k ∣ f x) : a ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨y, rfl⟩ := hf x ((dvd_pow_self _ k.succ_ne_zero).trans hx)
    rw [map_mul, pow_succ', ha.dvd_cancel_left] at hx
    exact pow_succ' a k ▸ mul_dvd_mul_left a (ih hx)
