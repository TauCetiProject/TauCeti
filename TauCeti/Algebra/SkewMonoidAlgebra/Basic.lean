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

It also provides ring-homomorphism extensionality with an arbitrary target semiring,
coefficient-support filtering (`SkewMonoidAlgebra.filter`,
`SkewMonoidAlgebra.filter_add_filter_not`), and a single-term convolution evaluation lemma
(`SkewMonoidAlgebra.coeff_mul_eq_of_forall_ne`).
-/

public section

namespace SkewMonoidAlgebra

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

/-- Restrict a skew monoid algebra element to the exponents satisfying `p`. -/
def filter {k G : Type*} [Zero k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) : SkewMonoidAlgebra k G :=
  ofCoeff (f.coeff.filter p)

/-- The coefficient of a filtered skew monoid algebra element agrees with `f.coeff` where `p`
holds and vanishes elsewhere. -/
@[simp]
theorem coeff_filter {k G : Type*} [Zero k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) (a : G) :
    (f.filter p).coeff a = if p a then f.coeff a else 0 :=
  Finsupp.filter_apply p f.coeff a

/-- Splitting a skew monoid algebra element along a predicate `p` and its negation recovers the
original element. -/
theorem filter_add_filter_not {k G : Type*} [AddCommMonoid k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) :
    f.filter p + f.filter (fun a ↦ ¬ p a) = f := by
  apply coeffAddEquiv.injective
  rw [map_add, coeffAddEquiv_apply, coeffAddEquiv_apply, coeffAddEquiv_apply]
  exact Finsupp.filter_add_filter_not f.coeff p

/-- If every other convolution term vanishes at `a * b`, the `(a * b)`-coefficient of `f * g`
equals the single contribution from exponent `a` in `f` and `b` in `g`. -/
theorem coeff_mul_eq_of_forall_ne {k G : Type*} [Semiring k] [Group G] [MulSemiringAction G k]
    {f g : SkewMonoidAlgebra k G} {a b : G}
    (h : ∀ x ∈ f.support, x ≠ a → g.coeff (x⁻¹ * (a * b)) = 0) :
    (f * g).coeff (a * b) = f.coeff a * (a • g.coeff b) := by
  classical
  rw [coeff_mul_left, Finsupp.sum]
  have hz : ∀ x ∈ f.coeff.support, x ≠ a → f.coeff x * (x • g.coeff (x⁻¹ * (a * b))) = 0 :=
    fun x hx hxa ↦ by rw [h x hx hxa, smul_zero, mul_zero]
  rw [Finset.sum_eq_single a hz (fun ha ↦ by rw [Finsupp.notMem_support_iff.mp ha, zero_mul]),
    inv_mul_cancel_left]

end SkewMonoidAlgebra
