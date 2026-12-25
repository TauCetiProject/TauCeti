/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.SingleObj

/-!
# Linear structure on the one-object category of an algebra

A ring `A` is a preadditive category `SingleObj A` with one object. When `A` is an algebra over a
commutative semiring `R`, the scalar action of `R` on `A` makes `SingleObj A` an `R`-linear
category. At `R = ℤ` this linear structure is definitionally Mathlib's `preadditiveIntLinear`
with `Ring.toIntAlgebra`, or with `Algebra.id ℤ` when `A = ℤ`. The isomorphism
`SingleObj Aᵐᵒᵖ ≌ (SingleObj A)ᵒᵖ` is additive.

## Main results

* `CategoryTheory.SingleObj.linear : Linear R (SingleObj A)`, an instance.
* `CategoryTheory.SingleObj.toEndAlgEquiv : A ≃ₐ[R] End (star A)`.
* The instances `(SingleObj.mulOppositeEquiv A).functor.Additive` and `.Linear R`.
* The instances making `MulEquiv.toSingleObjEquiv` of a ring isomorphism additive, and that of
  an `R`-algebra isomorphism additive and `R`-linear.
* The instances making `SingleObj.mapHom` of a ring homomorphism additive, and that of an
  `R`-algebra homomorphism additive and `R`-linear.
-/

public section

namespace CategoryTheory.SingleObj

/-- The ring of endomorphisms of the unique object of `SingleObj A` is canonically `A`. -/
def toEndRingEquiv (A : Type*) [Ring A] : A ≃+* End (star A) where
  __ := toEnd A
  -- The hom groups of `SingleObj A` use addition in `A`, and `End` inherits that addition.
  map_add' _ _ := rfl

/-- A ring element is sent to the endomorphism with that element as its underlying arrow. -/
@[simp]
theorem toEndRingEquiv_apply (A : Type*) [Ring A] (a : A) : toEndRingEquiv A a = End.of a :=
  (rfl)

/-- The inverse ring equivalence takes the underlying arrow of an endomorphism. -/
@[simp]
theorem toEndRingEquiv_symm_apply (A : Type*) [Ring A] (f : End (star A)) :
    (toEndRingEquiv A).symm f = f.asHom :=
  (rfl)

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- **`SingleObj A` is `R`-linear** for an `R`-algebra `A`, with the scalar action on `A`. At
`R = ℤ` it is definitionally `preadditiveIntLinear` with `Ring.toIntAlgebra`, or with
`Algebra.id ℤ` when `A = ℤ`. -/
instance linear : Linear R (SingleObj A) where
  homModule _ _ := inferInstanceAs (Module R A)
  smul_comp _ _ _ r f g := Algebra.mul_smul_comm (A := A) r g f
  comp_smul _ _ _ f r g := Algebra.smul_mul_assoc (A := A) r g f

/-- At `R = ℤ`, with the canonical algebra `Ring.toIntAlgebra`, `linear ℤ A` is Mathlib's
`preadditiveIntLinear` up to reducible and instance unfolding, so the two instances do not form a
non-definitional diamond. -/
example : Linear.preadditiveIntLinear (C := SingleObj A) = linear ℤ A := by
  with_reducible_and_instances rfl

/-- The same holds for `A = ℤ` with the algebra `Algebra.id ℤ`. -/
example : Linear.preadditiveIntLinear (C := SingleObj ℤ) = @linear ℤ ℤ _ _ (Algebra.id ℤ) := by
  with_reducible_and_instances rfl

/-- The `R`-algebra of endomorphisms of the unique object of `SingleObj A` is canonically `A`. -/
def toEndAlgEquiv : A ≃ₐ[R] End (star A) where
  __ := toEndRingEquiv A
  -- The scalar action on the hom group of `SingleObj A` is the action on `A`.
  map_smul' r a := by
    ext
    exact (End.smul_asHom r (End.of (X := star A) a)).symm

/-- A ring element is sent to the endomorphism with that element as its underlying arrow. -/
@[simp]
theorem toEndAlgEquiv_apply (a : A) : toEndAlgEquiv R A a = End.of a :=
  (rfl)

/-- The inverse algebra equivalence takes the underlying arrow of an endomorphism. -/
@[simp]
theorem toEndAlgEquiv_symm_apply (f : End (star A)) : (toEndAlgEquiv R A).symm f = f.asHom :=
  (rfl)

/-- The isomorphism
`SingleObj Aᵐᵒᵖ ≌ (SingleObj A)ᵒᵖ` is additive. -/
instance : (mulOppositeEquiv A).functor.Additive where
  map_add {_ _ f g} := by
    simp only [mulOppositeEquiv_functor_map]
    rfl

/-- The isomorphism `SingleObj Aᵐᵒᵖ ≌ (SingleObj A)ᵒᵖ` is `R`-linear. -/
instance : (mulOppositeEquiv A).functor.Linear R where
  map_smul {_ _} f r := by
    rw [mulOppositeEquiv_functor_map, mulOppositeEquiv_functor_map, ← Linear.op_smul]
    exact congrArg Quiver.Hom.op (MulOpposite.unop_smul r f)

variable {A} {B : Type*} [Ring B]

/-- The functor of one-object categories induced by a ring homomorphism is additive. -/
instance (g : A →+* B) : (mapHom A B (g : A →* B)).Additive where
  map_add {_ _ f f'} := map_add g f f'

/-- The equivalence of one-object categories induced by a ring isomorphism is additive. -/
instance (e : A ≃+* B) : e.toMulEquiv.toSingleObjEquiv.functor.Additive where
  map_add {_ _ f g} := map_add e f g

variable [Algebra R B]

/-- The functor of one-object categories induced by an `R`-algebra homomorphism is additive. The
instance for ring homomorphisms does not apply here: the coercion of `g` to a monoid homomorphism
does not go through `g.toRingHom`. -/
instance (g : A →ₐ[R] B) : (mapHom A B (g : A →* B)).Additive where
  map_add {_ _ f f'} := map_add g f f'

/-- The functor of one-object categories induced by an `R`-algebra homomorphism is `R`-linear. -/
instance (g : A →ₐ[R] B) : (mapHom A B (g : A →* B)).Linear R where
  map_smul f r := map_smul g r f

/-- The equivalence of one-object categories induced by an `R`-algebra isomorphism is additive.
The instance for ring isomorphisms does not apply here: `AlgEquiv` extends `RingEquiv`, so
`e.toRingEquiv.toMulEquiv` is indexed as `AlgEquiv.toMulEquiv e`. -/
instance (e : A ≃ₐ[R] B) : e.toRingEquiv.toMulEquiv.toSingleObjEquiv.functor.Additive where
  map_add {_ _ f g} := map_add e f g

/-- The equivalence of one-object categories induced by an `R`-algebra isomorphism is `R`-linear. -/
instance (e : A ≃ₐ[R] B) :
    e.toRingEquiv.toMulEquiv.toSingleObjEquiv.functor.Linear R where
  map_smul f r := map_smul e r f

end CategoryTheory.SingleObj
