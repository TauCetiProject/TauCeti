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

It also provides ring-homomorphism extensionality with an arbitrary target semiring, and the
instances saying that scalars `R` acting on the coefficients commute with, and form a scalar tower
over, multiplication in `SkewMonoidAlgebra k G` (`SkewMonoidAlgebra.smulCommClass_self` and
`SkewMonoidAlgebra.isScalarTower_self_of_isScalarTower`), generalizing Mathlib's
`SkewMonoidAlgebra.isScalarTower_self` from `R = k`. For a `k`-algebra `A` with an action of `G`
commuting with scalars, they are the hypotheses on the module structure of `A ⋊ G` under which a
corner of `A ⋊ G` is a `k`-algebra (`IsIdempotentElem.Corner.instAlgebra`).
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

section ScalarTower

variable {R : Type*} [DistribSMul R k]

/-- If scalars `R` form a scalar tower over multiplication in the coefficient semiring `k`, they
form one over multiplication in `SkewMonoidAlgebra k G`: `(r • x) * y = r • (x * y)`. -/
instance isScalarTower_self_of_isScalarTower [IsScalarTower R k k] :
    IsScalarTower R (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) where
  smul_assoc r x y := by
    induction x using induction_on with
    | zero => simp
    | single g a =>
      induction y using induction_on with
      | zero => simp
      | single h b => simp [smul_single, single_mul_single, smul_mul_assoc]
      | add y y' hy hy' => simp only [smul_eq_mul, mul_add, smul_add] at hy hy' ⊢; rw [hy, hy']
    | add x x' hx hx' => simp only [smul_eq_mul, add_mul, smul_add] at hx hx' ⊢; rw [hx, hx']

/-- If scalars `R` commute with multiplication in the coefficient semiring `k` and with the action
of `G` on `k`, they commute with multiplication in `SkewMonoidAlgebra k G`:
`x * (r • y) = r • (x * y)`. -/
instance smulCommClass_self [SMulCommClass R k k] [SMulCommClass G R k] :
    SMulCommClass R (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) where
  smul_comm r x y := by
    induction x using induction_on with
    | zero => simp
    | single g a =>
      induction y using induction_on with
      | zero => simp
      | single h b => simp [smul_single, single_mul_single, smul_comm g r b, mul_smul_comm]
      | add y y' hy hy' => simp only [smul_eq_mul, mul_add, smul_add] at hy hy' ⊢; rw [hy, hy']
    | add x x' hx hx' => simp only [smul_eq_mul, add_mul, smul_add] at hx hx' ⊢; rw [hx, hx']

end ScalarTower

end SkewMonoidAlgebra
