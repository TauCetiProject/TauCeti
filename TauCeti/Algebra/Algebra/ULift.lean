/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv

/-!
# Simultaneous universe lifting of algebras and their automorphisms

Lift both the scalar ring and an algebra, using Mathlib's `ULift.algebra'` scalar action.
If the structure map of an algebra is surjective, so is that of its universe lift. The
structure map of any algebra over `ULift ℤ` is the integer cast.
For an `R`-algebra `A`, the composite `R → ULift A → A` is the structure map of `A`
(`ULift.ringEquiv_comp_algebraMap`), and the composite `ULift R → R → ULift R` is the identity
(`ULift.algebraMap_comp_ringEquiv`).
The automorphism group of the lifted algebra is identified with the original automorphism
group by conjugating with the down/up equivalences. This identification allows cocycles
indexed by algebra automorphisms to be transported to larger universes.
-/

public section

universe u v w t t₁ t₂

attribute [local instance] ULift.algebra'

namespace ULift

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [Algebra R A]

/-- The algebra map between simultaneous universe lifts is the lift of the original algebra map. -/
theorem algebraMap_ulift :
    algebraMap (ULift.{t} R) (ULift.{t₁} A) = (algebraMap R A).ulift :=
  RingHom.ext fun _ ↦ rfl

/-- Lifting the scalar ring and the algebra commutes with their algebra maps. -/
theorem algebraMap_comp_ringEquiv_symm :
    (algebraMap (ULift.{t} R) (ULift.{t₁} A)).comp
        ((ULift.ringEquiv.symm : R ≃+* ULift.{t} R) : R →+* ULift.{t} R) =
      ((ULift.ringEquiv.symm : A ≃+* ULift.{t₁} A) : A →+* ULift.{t₁} A).comp
        (algebraMap R A) :=
  RingHom.ext fun _ ↦ rfl

/-- For an `R`-algebra `A`, the composite `R → ULift A → A` of the canonical maps is the structure
map of `A`. -/
@[simp]
theorem ringEquiv_comp_algebraMap :
    ((ULift.ringEquiv : ULift.{t} A ≃+* A) : ULift.{t} A →+* A).comp
      (algebraMap R (ULift.{t} A)) = algebraMap R A :=
  -- `ULift.ringEquiv` is `ULift.down` by definition.
  RingHom.ext fun r ↦ ULift.down_algebraMap.{u, v, t} r

/-- The composite `ULift R → R → ULift R` of the canonical maps is the identity. -/
@[simp]
theorem algebraMap_comp_ringEquiv :
    (algebraMap R (ULift.{t} R)).comp
      ((ULift.ringEquiv : ULift.{t} R ≃+* R) : ULift.{t} R →+* R) = RingHom.id (ULift.{t} R) :=
  -- `ULift.ringEquiv` is `ULift.down` by definition.
  RingHom.ext fun x ↦
    ULift.ext ((ULift.down_algebraMap x.down).trans (Algebra.algebraMap_self_apply x.down))

/-- If `algebraMap R A` is surjective, then so is the structure map of the lifted algebra
`ULift A` over the same scalar ring. -/
theorem algebraMap_surjective (h : Function.Surjective (algebraMap R A)) :
    Function.Surjective (algebraMap R (ULift.{t} A)) := fun y ↦
  (h y.down).imp fun _ hr ↦ ULift.down_injective ((ULift.down_algebraMap _).trans hr)

/-- The structure map of any algebra over `ULift ℤ` is the integer cast of the underlying
integer. -/
@[simp]
theorem algebraMap_int_apply {B : Type*} [Ring B] [Algebra (ULift.{t} ℤ) B] (r : ULift.{t} ℤ) :
    algebraMap (ULift.{t} ℤ) B r = (r.down : B) := by
  have h : (algebraMap (ULift.{t} ℤ) B).comp ULift.ringEquiv.symm.toRingHom = Int.castRingHom B :=
    RingHom.ext_int _ _
  exact DFunLike.congr_fun h r.down

end ULift

namespace AlgEquiv

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [Algebra R A]
  {B : Type w} [Semiring B] [Algebra R B]

/-- Lift an algebra equivalence together with its scalar ring. -/
def ulift (e : A ≃ₐ[R] B) : ULift.{t₁} A ≃ₐ[ULift.{t} R] ULift.{t₂} B :=
  AlgEquiv.ofAlgHom e.toAlgHom.ulift e.symm.toAlgHom.ulift
    (by ext x; exact e.apply_symm_apply x.down)
    (by ext x; exact e.symm_apply_apply x.down)

@[simp]
theorem ulift_apply (e : A ≃ₐ[R] B) (x : ULift.{t₁} A) :
    (e.ulift : ULift.{t₁} A ≃ₐ[ULift.{t} R] ULift.{t₂} B) x =
      ULift.up (e x.down) := (rfl)

@[simp]
theorem ulift_symm_apply (e : A ≃ₐ[R] B) (x : ULift.{t₂} B) :
    (e.ulift : ULift.{t₁} A ≃ₐ[ULift.{t} R] ULift.{t₂} B).symm x =
      ULift.up (e.symm x.down) := (rfl)

/-- Lifting both scalars and the algebra preserves its full automorphism group. -/
def uliftAutEquiv : (A ≃ₐ[R] A) ≃* (ULift.{t} A ≃ₐ[ULift.{t} R] ULift.{t} A) where
  toFun := ulift
  invFun e := AlgEquiv.ofCommutes (ULift.ringEquiv.symm.trans (e.toRingEquiv.trans ULift.ringEquiv))
    fun r => congrArg ULift.down (e.commutes (ULift.up r))
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl
  map_mul' e f := by ext x; rfl

@[simp]
theorem uliftAutEquiv_apply (e : A ≃ₐ[R] A) (x : ULift.{t} A) :
    uliftAutEquiv e x = ULift.up (e x.down) := (rfl)

@[simp]
theorem uliftAutEquiv_symm_apply
    (e : ULift.{t} A ≃ₐ[ULift.{t} R] ULift.{t} A) (x : A) :
    uliftAutEquiv.symm e x = (e (ULift.up x)).down := (rfl)

/-- The inverse automorphism transport intertwines the up map with evaluation. -/
theorem uliftAutEquiv_symm_apply_up
    (e : ULift.{t} A ≃ₐ[ULift.{t} R] ULift.{t} A) (x : A) :
    ULift.ringEquiv.symm (uliftAutEquiv.symm e x) = e (ULift.ringEquiv.symm x) := by
  apply ULift.down_injective
  exact uliftAutEquiv_symm_apply e x

end AlgEquiv
