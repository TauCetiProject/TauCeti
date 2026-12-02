/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Opposites

/-!
# Commutative algebras over `ULift ℤ` are commutative rings

Every commutative ring is uniquely an algebra over `ULift.{u} ℤ`, and every ring homomorphism
between such rings is automatically `ULift ℤ`-linear. This file packages this as an equivalence
of categories `CommAlgCat.{u} (ULift.{u} ℤ) ≌ CommRingCat.{u}`, the commutative counterpart of
Mathlib's `AlgCat.intEquivalence`. The universe lift of `ℤ` is what lets the base ring live in
the same universe `u` as the test algebras.

We also record the induced equivalences of opposite categories and of presheaf categories on
the affine sites `(CommAlgCat.{u} (ULift.{u} ℤ))ᵒᵖ` and `CommRingCat.{u}ᵒᵖ`, which are used to
transport the relative functor-of-points theory over `ULift ℤ` to the absolute setting.

## Main declarations

* `TauCeti.CommAlgCat.algebraMap_uliftInt`: the structure map of any `ULift ℤ`-algebra is the
  integer cast.
* `TauCeti.CommAlgCat.intEquiv`: the equivalence `CommAlgCat.{u} (ULift.{u} ℤ) ≌ CommRingCat.{u}`,
  whose functor is the forgetful functor.
* `TauCeti.CommAlgCat.intEquivOp`: the induced equivalence of the opposite categories.
* `TauCeti.CommAlgCat.intPresheafEquiv`: the induced equivalence of presheaf categories
  `(CommAlgCat.{u} (ULift.{u} ℤ))ᵒᵖᵒᵖ ⥤ Type w ≌ CommRingCat.{u}ᵒᵖᵒᵖ ⥤ Type w`.
-/

@[expose] public section

open CategoryTheory Opposite

universe w u

namespace TauCeti.CommAlgCat

/-- The structure map of any algebra over `ULift ℤ` is the integer cast of the underlying
integer. -/
@[simp]
lemma algebraMap_uliftInt {A : Type*} [Ring A] [Algebra (ULift.{u} ℤ) A] (r : ULift.{u} ℤ) :
    algebraMap (ULift.{u} ℤ) A r = (r.down : A) := by
  have h : (algebraMap (ULift.{u} ℤ) A).comp ULift.ringEquiv.symm.toRingHom = Int.castRingHom A :=
    RingHom.ext_int _ _
  exact DFunLike.congr_fun h r.down

/-- Commutative algebras over `ULift.{u} ℤ` are equivalent to commutative rings in universe `u`.
The functor is the forgetful functor; the inverse equips a ring with its unique `ULift ℤ`-algebra
structure `ULift.algebra'`. -/
noncomputable def intEquiv : _root_.CommAlgCat.{u} (ULift.{u} ℤ) ≌ CommRingCat.{u} where
  functor := forget₂ _ _
  inverse.obj A := letI := ULift.algebra' ℤ A; _root_.CommAlgCat.of (ULift.{u} ℤ) A
  inverse.map {A B} f :=
    letI := ULift.algebra' ℤ A
    letI := ULift.algebra' ℤ B
    _root_.CommAlgCat.ofHom { toRingHom := f.hom, commutes' := fun r => by simp }
  unitIso := NatIso.ofComponents fun A ↦ _root_.CommAlgCat.isoMk <|
    @AlgEquiv.ofRingEquiv _ _ _ _ _ _ _ (ULift.algebra' ℤ A) (.refl A) fun r ↦ by simp
  counitIso := Iso.refl _

@[simp]
lemma intEquiv_functor : intEquiv.{u}.functor = forget₂ _ _ :=
  rfl

@[simp]
lemma intEquiv_inverse_map_hom_apply {A B : CommRingCat.{u}} (f : A ⟶ B) (x : A) :
    (intEquiv.inverse.map f).hom x = f x :=
  rfl

@[simp]
lemma intEquiv_unitIso_hom_app_hom_apply (A : _root_.CommAlgCat.{u} (ULift.{u} ℤ)) (x : A) :
    _root_.CommAlgCat.Hom.hom (A := A) (B := intEquiv.inverse.obj (CommRingCat.of A))
      (intEquiv.unitIso.hom.app A) x = x :=
  rfl

@[simp]
lemma intEquiv_unitIso_inv_app_hom_apply (A : _root_.CommAlgCat.{u} (ULift.{u} ℤ)) (x : A) :
    _root_.CommAlgCat.Hom.hom (A := intEquiv.inverse.obj (CommRingCat.of A)) (B := A)
      (intEquiv.unitIso.inv.app A) x = x :=
  rfl

@[simp]
lemma intEquiv_counitIso_hom_app (A : CommRingCat.{u}) :
    intEquiv.counitIso.hom.app A = 𝟙 A :=
  rfl

@[simp]
lemma intEquiv_counitIso_inv_app (A : CommRingCat.{u}) :
    intEquiv.counitIso.inv.app A = 𝟙 A :=
  rfl

instance : (forget₂ (_root_.CommAlgCat.{u} (ULift.{u} ℤ)) CommRingCat.{u}).IsEquivalence :=
  inferInstanceAs intEquiv.functor.IsEquivalence

/-- The equivalence of affine sites `(CommAlgCat.{u} (ULift.{u} ℤ))ᵒᵖ ≌ CommRingCat.{u}ᵒᵖ`
induced by `intEquiv`. -/
noncomputable abbrev intEquivOp :
    (_root_.CommAlgCat.{u} (ULift.{u} ℤ))ᵒᵖ ≌ CommRingCat.{u}ᵒᵖ :=
  intEquiv.op

/-- The equivalence of presheaf categories on the affine sites over `ULift.{u} ℤ` and the
absolute affine site, induced by `intEquiv`. A presheaf `F` on the relative site is sent to
`A ↦ F (A viewed as a ULift ℤ-algebra)`. -/
noncomputable abbrev intPresheafEquiv :
    ((_root_.CommAlgCat.{u} (ULift.{u} ℤ))ᵒᵖᵒᵖ ⥤ Type w) ≌ (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ Type w) :=
  intEquivOp.op.congrLeft

@[simp]
lemma intPresheafEquiv_functor_obj_obj (F : (_root_.CommAlgCat.{u} (ULift.{u} ℤ))ᵒᵖᵒᵖ ⥤ Type w)
    (A : CommRingCat.{u}) :
    (intPresheafEquiv.functor.obj F).obj (op (op A)) = F.obj (op (op (intEquiv.inverse.obj A))) :=
  rfl

@[simp]
lemma intPresheafEquiv_inverse_obj_obj (F : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ Type w)
    (A : _root_.CommAlgCat.{u} (ULift.{u} ℤ)) :
    (intPresheafEquiv.inverse.obj F).obj (op (op A)) = F.obj (op (op (intEquiv.functor.obj A))) :=
  rfl

end TauCeti.CommAlgCat


