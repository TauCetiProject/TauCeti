/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.CategoryTheory.Center.Localization
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Center.Basic
public import TauCeti.CategoryTheory.Center.Linear

/-!
# The centre of a category along an equivalence

An equivalence `e : C ≌ D` identifies the centres of `C` and `D`. The image of `z : CatCenter C` is
the only element of `CatCenter D` whose component at `e.functor.obj X` is `e.functor.map (z.app X)`,
for every `X`. The identification is multiplicative; it is a ring isomorphism if `e.functor` is
additive, and an isomorphism of `R`-algebras if `e.functor` is `R`-linear.

The functor `e.functor` is a localization at the isomorphisms of `C`, so the underlying map is
Mathlib's `CategoryTheory.CatCenter.localization`.

## Main definitions

* `CategoryTheory.Equivalence.catCenterMulEquiv`: the isomorphism of monoids.
* `CategoryTheory.Equivalence.catCenterRingEquiv`: the isomorphism of rings.
* `CategoryTheory.Equivalence.catCenterAlgEquiv`: the isomorphism of algebras.

## Main results

* `CategoryTheory.Equivalence.catCenterMulEquiv_app_functor_obj`,
  `CategoryTheory.Equivalence.catCenterMulEquiv_symm_app_inverse_obj` and
  `CategoryTheory.Equivalence.catCenterMulEquiv_app`: the components.
* `CategoryTheory.Equivalence.eq_catCenterMulEquiv_iff`: the components at the objects
  `e.functor.obj X` characterize the image.
* `CategoryTheory.Equivalence.catCenterMulEquiv_refl`,
  `CategoryTheory.Equivalence.catCenterMulEquiv_symm`,
  `CategoryTheory.Equivalence.catCenterMulEquiv_trans` and
  `CategoryTheory.Equivalence.catCenterMulEquiv_congr`: the identity, the inverse, composition, and
  invariance under isomorphisms of functors.
-/

public section

namespace CategoryTheory.Equivalence

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

private instance isLocalization_functor (e : C ≌ D) :
    e.functor.IsLocalization (MorphismProperty.isomorphisms C) :=
  .of_isEquivalence _ _ le_rfl

private instance isLocalization_inverse (e : C ≌ D) :
    e.inverse.IsLocalization (MorphismProperty.isomorphisms D) :=
  .of_isEquivalence _ _ le_rfl

/-- **The centre of a category along an equivalence.** The image of `z` has the component
`e.functor.map (z.app X)` at `e.functor.obj X`. -/
noncomputable def catCenterMulEquiv (e : C ≌ D) : CatCenter C ≃* CatCenter D where
  toFun z := z.localization e.functor (MorphismProperty.isomorphisms C)
  invFun w := w.localization e.inverse (MorphismProperty.isomorphisms D)
  left_inv z := CatCenter.ext _ _ fun X ↦ by
    let i : e.inverse.obj (e.functor.obj X) ≅ X := (e.unitIso.app X).symm
    rw [← CatCenter.inv_comp_app_comp_hom _ i]
    simp [i]
  right_inv w := CatCenter.ext _ _ fun Y ↦ by
    let i : e.functor.obj (e.inverse.obj Y) ≅ Y := e.counitIso.app Y
    rw [← CatCenter.inv_comp_app_comp_hom _ i]
    simp [i]
  map_mul' z w := CatCenter.localization_mul z w _ _

/-- The component of the transported element at an object in the image of the functor. -/
@[simp]
theorem catCenterMulEquiv_app_functor_obj (e : C ≌ D) (z : CatCenter C) (X : C) :
    (e.catCenterMulEquiv z).app (e.functor.obj X) = e.functor.map (z.app X) :=
  CatCenter.localization_app z e.functor (MorphismProperty.isomorphisms C) X

/-- The component of the inverse transport at an object in the image of the inverse functor. -/
@[simp]
theorem catCenterMulEquiv_symm_app_inverse_obj (e : C ≌ D) (w : CatCenter D) (Y : D) :
    (e.catCenterMulEquiv.symm w).app (e.inverse.obj Y) = e.inverse.map (w.app Y) :=
  CatCenter.localization_app w e.inverse (MorphismProperty.isomorphisms D) Y

/-- The component of the transported element at an arbitrary object is the conjugate by the counit
of the image of a component. -/
theorem catCenterMulEquiv_app (e : C ≌ D) (z : CatCenter C) (Y : D) :
    (e.catCenterMulEquiv z).app Y =
      e.counitInv.app Y ≫ e.functor.map (z.app (e.inverse.obj Y)) ≫ e.counit.app Y := by
  let i : e.functor.obj (e.inverse.obj Y) ≅ Y := e.counitIso.app Y
  rw [← CatCenter.inv_comp_app_comp_hom _ i, catCenterMulEquiv_app_functor_obj]
  simp [i]

/-- The transported element is the only one with the components `e.functor.map (z.app X)`. -/
theorem eq_catCenterMulEquiv_iff (e : C ≌ D) {z : CatCenter C} {w : CatCenter D} :
    w = e.catCenterMulEquiv z ↔ ∀ X, w.app (e.functor.obj X) = e.functor.map (z.app X) := by
  refine ⟨fun h X ↦ by rw [h, catCenterMulEquiv_app_functor_obj], fun h ↦ ?_⟩
  exact CatCenter.ext_of_localization e.functor (MorphismProperty.isomorphisms C) _ _ fun X ↦ by
    rw [h, catCenterMulEquiv_app_functor_obj]

/-- The identity equivalence transports the centre by the identity. -/
@[simp]
theorem catCenterMulEquiv_refl : (Equivalence.refl (C := C)).catCenterMulEquiv = .refl _ :=
  MulEquiv.ext fun _ ↦ ((eq_catCenterMulEquiv_iff _).mpr fun _ ↦ rfl).symm

/-- The inverse equivalence transports the centre by the inverse isomorphism. -/
@[simp]
theorem catCenterMulEquiv_symm (e : C ≌ D) :
    e.symm.catCenterMulEquiv = e.catCenterMulEquiv.symm :=
  MulEquiv.ext fun w ↦ ((eq_catCenterMulEquiv_iff _).mpr
    (e.catCenterMulEquiv_symm_app_inverse_obj w)).symm

/-- A composite of equivalences transports the centre by the composite isomorphism. -/
@[simp]
theorem catCenterMulEquiv_trans (e : C ≌ D) (f : D ≌ E) :
    (e.trans f).catCenterMulEquiv = e.catCenterMulEquiv.trans f.catCenterMulEquiv :=
  MulEquiv.ext fun z ↦ ((eq_catCenterMulEquiv_iff _).mpr fun X ↦ by simp).symm

/-- Equivalences with isomorphic functors transport the centre in the same way. -/
theorem catCenterMulEquiv_congr {e f : C ≌ D} (i : e.functor ≅ f.functor) :
    e.catCenterMulEquiv = f.catCenterMulEquiv :=
  MulEquiv.ext fun z ↦ (eq_catCenterMulEquiv_iff f).mpr fun X ↦ by
    rw [← CatCenter.inv_comp_app_comp_hom _ (i.app X), catCenterMulEquiv_app_functor_obj]
    simp

section Preadditive

variable [Preadditive C] [Preadditive D] (e : C ≌ D) [e.functor.Additive]

/-- An additive equivalence identifies the centres as rings. -/
noncomputable def catCenterRingEquiv : CatCenter C ≃+* CatCenter D where
  __ := e.catCenterMulEquiv
  map_add' z w := CatCenter.localization_add z w e.functor (MorphismProperty.isomorphisms C)

/-- The ring isomorphism has the values of the isomorphism of monoids. -/
@[simp]
theorem catCenterRingEquiv_apply (z : CatCenter C) :
    e.catCenterRingEquiv z = e.catCenterMulEquiv z :=
  (rfl)

/-- The inverse ring isomorphism has the values of the inverse isomorphism of monoids. -/
@[simp]
theorem catCenterRingEquiv_symm_apply (w : CatCenter D) :
    e.catCenterRingEquiv.symm w = e.catCenterMulEquiv.symm w :=
  (rfl)

/-- A linear equivalence identifies the centres as algebras. -/
noncomputable def catCenterAlgEquiv (R : Type*) [CommSemiring R] [Linear R C] [Linear R D]
    [e.functor.Linear R] : CatCenter C ≃ₐ[R] CatCenter D :=
  AlgEquiv.ofCommutes e.catCenterRingEquiv fun r ↦ by
    rw [catCenterRingEquiv_apply, eq_comm, eq_catCenterMulEquiv_iff]
    simp [CatCenter.algebraMap_app, Functor.map_smul]

variable (R : Type*) [CommSemiring R] [Linear R C] [Linear R D] [e.functor.Linear R]

/-- The algebra isomorphism has the values of the isomorphism of monoids. -/
@[simp]
theorem catCenterAlgEquiv_apply (z : CatCenter C) :
    e.catCenterAlgEquiv R z = e.catCenterMulEquiv z :=
  (rfl)

/-- The inverse algebra isomorphism has the values of the inverse isomorphism of monoids. -/
@[simp]
theorem catCenterAlgEquiv_symm_apply (w : CatCenter D) :
    (e.catCenterAlgEquiv R).symm w = e.catCenterMulEquiv.symm w :=
  (rfl)

end Preadditive

end CategoryTheory.Equivalence
