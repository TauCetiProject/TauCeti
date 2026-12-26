/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.ZMod.Basic

/-!
# Homomorphisms of `ZMod n`-algebras

A ring homomorphism between `ZMod n`-algebras is automatically `ZMod n`-linear, as over `ℚ`
(`RingHom.equivRatAlgHom`).

## Main declarations

* `ZMod.natCast_eq_zero_of_algebra`: `n` vanishes in every `ZMod n`-algebra.
* `RingHom.equivZModAlgHom`: ring homomorphisms between `ZMod n`-algebras are the same as
  `ZMod n`-algebra homomorphisms.
-/

public section

/-- The number `n` vanishes in every `ZMod n`-algebra. -/
theorem ZMod.natCast_eq_zero_of_algebra (n : ℕ) (R : Type*) [Semiring R] [Algebra (ZMod n) R] :
    (n : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod n) R), ZMod.natCast_self, map_zero]

variable (n : ℕ) (R S : Type*) [Semiring R] [Semiring S] [Algebra (ZMod n) R] [Algebra (ZMod n) S]

/-- The equivalence between ring homomorphisms and `ZMod n`-algebra homomorphisms of
`ZMod n`-algebras. -/
def RingHom.equivZModAlgHom : (R →+* S) ≃ (R →ₐ[ZMod n] S) where
  toFun f := { f with
    commutes' x := RingHom.congr_fun
      (Subsingleton.elim (f.comp (algebraMap (ZMod n) R)) (algebraMap (ZMod n) S)) x }
  invFun f := f

variable {R S}

/-- The `ZMod n`-algebra homomorphism of a ring homomorphism has the same values. -/
@[simp]
theorem RingHom.equivZModAlgHom_apply_apply (f : R →+* S) (x : R) :
    RingHom.equivZModAlgHom n R S f x = f x :=
  (rfl)

/-- The `ZMod n`-algebra homomorphism of a ring homomorphism `f` coerces to `f`. -/
@[simp]
theorem RingHom.coe_equivZModAlgHom_apply (f : R →+* S) :
    (RingHom.equivZModAlgHom n R S f : R →+* S) = f :=
  (rfl)

/-- The ring homomorphism of a `ZMod n`-algebra homomorphism is its coercion. -/
@[simp]
theorem RingHom.equivZModAlgHom_symm_apply (f : R →ₐ[ZMod n] S) :
    (RingHom.equivZModAlgHom n R S).symm f = f :=
  (rfl)
