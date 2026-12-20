/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent

/-!
# Exponent of the range of a homomorphism

A power of a homomorphism into a commutative monoid is trivial exactly when that power
kills every element of its range. This identifies the exponent of the range with the
order of the homomorphism, even when the range is infinite.
-/

public section

namespace MonoidHom

/-- The exponent of the range of a homomorphism into a commutative monoid equals the
order of the homomorphism. -/
@[to_additive /-- The exponent of the range of a homomorphism into an additive commutative
monoid equals the additive order of the homomorphism. -/]
theorem exponent_mrange_eq_orderOf {A B : Type*} [MulOneClass A] [CommMonoid B]
    (f : A →* B) : Monoid.exponent (mrange f) = orderOf f := by
  rw [← Nat.dvd_right_iff_eq]
  intro n
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one, f.mrangeRestrict_surjective.forall,
    orderOf_dvd_iff_pow_eq_one, MonoidHom.ext_iff]
  simp only [Subtype.ext_iff, SubmonoidClass.coe_pow, OneMemClass.coe_one,
    coe_mrangeRestrict, pow_apply, one_apply]

/-- The exponent of the range of a group homomorphism into a commutative group equals the
order of the homomorphism. -/
@[to_additive /-- The exponent of the range of a homomorphism into an additive commutative
group equals the additive order of the homomorphism. -/]
theorem exponent_range_eq_orderOf {A B : Type*} [Group A] [CommGroup B]
    (f : A →* B) : Monoid.exponent f.range = orderOf f :=
  f.exponent_mrange_eq_orderOf

end MonoidHom
