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

It also provides ring-homomorphism extensionality with an arbitrary target semiring.
-/

public section

namespace SkewMonoidAlgebra

variable {k G R : Type*} [Semiring k] [Monoid G] [MulSemiringAction G k] [Semiring R]

/-- Ring homomorphisms out of a skew monoid algebra are determined by the coefficients
and the monoid generators, with no restriction on the target semiring. -/
theorem ringHom_ext_of {f g : SkewMonoidAlgebra k G →+* R}
    (h₁ : ∀ b, f (single 1 b) = g (single 1 b))
    (h_of : ∀ a, f (single a 1) = g (single a 1)) : f = g := by
  apply RingHom.toAddMonoidHom_injective
  apply addHom_ext
  intro a b
  have hs : single a b = single 1 b * single a (1 : k) := by
    simp [single_mul_single]
  -- The additive projections have the same evaluation function as the ring homomorphisms.
  calc
    f (single a b) = f (single 1 b) * f (single a 1) := by rw [hs, map_mul]
    _ = g (single 1 b) * g (single a 1) := congrArg₂ (· * ·) (h₁ b) (h_of a)
    _ = g (single a b) := by rw [← map_mul, ← hs]

/-- `SkewMonoidAlgebra.liftNCRingHom f g h` sends `single a b` to `f b * g a`. -/
@[simp]
theorem liftNCRingHom_single (f : k →+* R) (g : G →* R)
    (h_comm : ∀ {x y}, f (y • x) * g y = g y * f x) (a : G) (b : k) :
    liftNCRingHom f g h_comm (single a b) = f b * g a :=
  liftNC_single _ _ _ _

end SkewMonoidAlgebra
