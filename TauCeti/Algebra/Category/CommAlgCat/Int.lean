/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.Algebra.ULift

/-!
# Commutative algebras over `ULift ℤ` are commutative rings

Every commutative ring is uniquely an algebra over `ULift.{u} ℤ`, and every ring homomorphism
between such rings is automatically `ULift ℤ`-linear. This file packages this as an equivalence
of categories `CommAlgCat.{u} (ULift.{u} ℤ) ≌ CommRingCat.{u}`, the commutative counterpart of
Mathlib's `AlgCat.intEquivalence`. The universe lift of `ℤ` is what lets the base ring live in
the same universe `u` as the test algebras.

The induced equivalences of the affine sites and of their presheaf categories are Mathlib's
`intEquivalence.op` and `intEquivalence.op.op.congrLeft`; their objects and morphisms are
computed by the `simp` lemmas of `Equivalence.op` and `Equivalence.congrLeft` together with
the lemmas below.

## Main declarations

* `TauCeti.CommAlgCat.intEquivalence`: the equivalence
  `CommAlgCat.{u} (ULift.{u} ℤ) ≌ CommRingCat.{u}`, whose functor is the forgetful functor.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.CommAlgCat

/-- Commutative algebras over `ULift.{u} ℤ` are equivalent to commutative rings in universe `u`.
The functor is the forgetful functor; the inverse equips a ring with its unique `ULift ℤ`-algebra
structure `ULift.algebra'`. -/
@[expose, simps! functor]
noncomputable def intEquivalence : _root_.CommAlgCat.{u} (ULift.{u} ℤ) ≌ CommRingCat.{u} where
  functor := forget₂ _ _
  inverse.obj A := letI := ULift.algebra' ℤ A; _root_.CommAlgCat.of (ULift.{u} ℤ) A
  inverse.map {A B} f :=
    letI := ULift.algebra' ℤ A
    letI := ULift.algebra' ℤ B
    _root_.CommAlgCat.ofHom { toRingHom := f.hom, commutes' := fun r => by simp }
  unitIso := NatIso.ofComponents fun A ↦ _root_.CommAlgCat.isoMk <|
    @AlgEquiv.ofRingEquiv _ _ _ _ _ _ _ (ULift.algebra' ℤ A) (.refl A) fun r ↦ by simp
  counitIso := Iso.refl _

/-- The underlying ring of `intEquivalence.inverse.obj A` is `A`. -/
@[simp]
lemma coe_intEquivalence_inverse_obj (A : CommRingCat.{u}) :
    (intEquivalence.inverse.obj A : Type u) = A :=
  (rfl)

@[simp]
lemma intEquivalence_inverse_map_hom_apply {A B : CommRingCat.{u}} (f : A ⟶ B) (x : A) :
    (intEquivalence.inverse.map f).hom x = f x :=
  (rfl)

@[simp]
lemma intEquivalence_unitIso_hom_app_hom_apply (A : _root_.CommAlgCat.{u} (ULift.{u} ℤ)) (x : A) :
    _root_.CommAlgCat.Hom.hom (A := A) (B := intEquivalence.inverse.obj (CommRingCat.of A))
      (intEquivalence.unitIso.hom.app A) x = x :=
  (rfl)

@[simp]
lemma intEquivalence_unitIso_inv_app_hom_apply (A : _root_.CommAlgCat.{u} (ULift.{u} ℤ)) (x : A) :
    _root_.CommAlgCat.Hom.hom (A := intEquivalence.inverse.obj (CommRingCat.of A)) (B := A)
      (intEquivalence.unitIso.inv.app A) x = x :=
  (rfl)

@[simp]
lemma intEquivalence_counitIso_hom_app (A : CommRingCat.{u}) :
    intEquivalence.counitIso.hom.app A = 𝟙 A :=
  (rfl)

@[simp]
lemma intEquivalence_counitIso_inv_app (A : CommRingCat.{u}) :
    intEquivalence.counitIso.inv.app A = 𝟙 A :=
  (rfl)

instance : (forget₂ (_root_.CommAlgCat.{u} (ULift.{u} ℤ)) CommRingCat.{u}).IsEquivalence :=
  inferInstanceAs intEquivalence.functor.IsEquivalence

end TauCeti.CommAlgCat
