/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-!
# Basic lemmas on the skew monoid algebra

This file records `SkewMonoidAlgebra.liftNCRingHom_single`, the value of the ring homomorphism
`SkewMonoidAlgebra.liftNCRingHom f g h : SkewMonoidAlgebra k G →+* R` on `single a b`. It is the
skew counterpart of Mathlib's `MonoidAlgebra.liftNCRingHom_single`.

It also provides ring-homomorphism extensionality with an arbitrary target semiring and shows
that monomials with unit exponent and unit coefficient are units
(`SkewMonoidAlgebra.isUnit_single`).
-/

public section

namespace SkewMonoidAlgebra

section

variable {k G R : Type*} [Semiring k] [Monoid G] [MulSemiringAction G k] [Semiring R]

/-- Ring homomorphisms from a skew monoid algebra to any semiring agree if they agree
on all `single 1 b` and all `single a 1`. -/
theorem ringHom_ext_of {f g : SkewMonoidAlgebra k G →+* R}
    (h₁ : ∀ b, f (single 1 b) = g (single 1 b))
    (h_of : ∀ a, f (single a 1) = g (single a 1)) : f = g := by
  apply RingHom.toAddMonoidHom_injective
  apply addHom_ext
  intro a b
  have hs : single a b = single 1 b * single a (1 : k) := by
    simp [single_mul_single]
  simp only [AddMonoidHom.coe_ofClass, hs, map_mul, h₁, h_of]

/-- `SkewMonoidAlgebra.liftNCRingHom f g h` sends `single a b` to `f b * g a`. -/
@[simp]
theorem liftNCRingHom_single (f : k →+* R) (g : G →* R)
    (h_comm : ∀ {x y}, f (y • x) * g y = g y * f x) (a : G) (b : k) :
    liftNCRingHom f g h_comm (single a b) = f b * g a :=
  liftNC_single _ _ _ _

end

/-- A monomial whose exponent and coefficient are units is a unit. -/
theorem isUnit_single {G R : Type*} [Monoid G] [Semiring R] [MulSemiringAction G R] {a : G}
    {c : R} (ha : IsUnit a) (hc : IsUnit c) : IsUnit (single a c) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨c, rfl⟩ := hc
  refine ⟨⟨single a.val c.val, single a⁻¹.val (a⁻¹.val • c⁻¹.val), ?_, ?_⟩, rfl⟩
  · rw [single_mul_single, smul_smul, Units.mul_inv, one_smul, Units.mul_inv, one_def]
  · rw [single_mul_single, ← smul_mul', Units.inv_mul, Units.inv_mul, smul_one, one_def]

end SkewMonoidAlgebra
