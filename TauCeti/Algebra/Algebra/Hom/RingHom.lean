/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom

/-!
# Algebra homomorphisms as compatible ring homomorphisms

For semirings `A` and `B` that are algebras over a commutative semiring `R`, an `R`-algebra
homomorphism `A →ₐ[R] B` is a ring homomorphism `A →+* B` whose composite with the structure map
of `A` is the structure map of `B` (`AlgHom.equivRingHomSubtype`).

## Main definitions

* `AlgHom.equivRingHomSubtype`: the equivalence between `R`-algebra homomorphisms `A →ₐ[R] B` and
  ring homomorphisms `f : A →+* B` with `f.comp (algebraMap R A) = algebraMap R B`.
-/

public section

namespace AlgHom

variable (R A B : Type*) [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- `R`-algebra homomorphisms `A →ₐ[R] B` are the ring homomorphisms `A →+* B` compatible with the
structure maps. -/
def equivRingHomSubtype :
    (A →ₐ[R] B) ≃ {f : A →+* B // f.comp (algebraMap R A) = algebraMap R B} where
  toFun g := ⟨g, g.comp_algebraMap⟩
  invFun f := { f.val with commutes' := RingHom.congr_fun f.property }
  left_inv _ := rfl
  right_inv _ := rfl

variable {R A B}

@[simp]
theorem coe_equivRingHomSubtype_apply (g : A →ₐ[R] B) :
    (equivRingHomSubtype R A B g : A →+* B) = g :=
  (rfl)

@[simp]
theorem equivRingHomSubtype_symm_apply
    (f : {f : A →+* B // f.comp (algebraMap R A) = algebraMap R B}) (a : A) :
    (equivRingHomSubtype R A B).symm f a = f.val a :=
  (rfl)

/-- An equation between a composite of algebra homomorphisms and an algebra homomorphism, for the
underlying ring homomorphisms. -/
theorem toRingHom_comp_toRingHom_of_comp_eq {k A₁ A₂ A₃ : Type*} [CommSemiring k]
    [Semiring A₁]
    [Semiring A₂] [Semiring A₃] [Algebra k A₁] [Algebra k A₂] [Algebra k A₃] {f : A₁ →ₐ[k] A₂}
    {g : A₂ →ₐ[k] A₃} {e : A₁ →ₐ[k] A₃} (h : g.comp f = e) :
    (g : A₂ →+* A₃).comp (f : A₁ →+* A₂) = e := by
  rw [← h, AlgHom.comp_toRingHom]

end AlgHom
