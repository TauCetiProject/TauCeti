/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ShiftClosure.Basic
public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Shifting formal shifts

Translation by `a` sends `X{r}` to `X{r+a}` and acts as the identity on underlying
morphisms. Zero, addition and inverse comparisons give coherent shifts. The native
`HasShift` convention is `X⟦n⟧ = X{-n}`: thus `ShiftedHom X Y d` is the degree-`d` piece
of the full morphism module, and its composition is the original, unsigned composition.

The coherent shift action uses Mathlib's `ShiftMkCore` and `hasShiftMk`; homogeneous
composition uses its `ShiftedHom.comp`. The full-module regrading is `InternalGrading.shift`.
-/

public section

namespace TauCeti.GradedShiftClosure

open CategoryTheory

universe v u w

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (G : HomGrading k C)

/-- Translate the internal shift amount, without changing the underlying object. -/
abbrev shiftObj (X : GradedShiftClosure G) (a : ℤ) : GradedShiftClosure G :=
  ⟨X.obj, X.shift + a⟩

/-- Translation of formal shifts, acting identically on underlying morphisms. The object
map is reducible so that morphisms to explicitly shifted objects can be used directly. -/
@[expose, implicit_reducible]
def shiftFunctor (a : ℤ) : GradedShiftClosure G ⥤ GradedShiftClosure G where
  obj X := shiftObj G X a
  map f := ⟨f.val, by simpa only [shiftObj, add_sub_add_right_eq_sub] using f.property⟩

@[simp] theorem shiftFunctor_obj (X : GradedShiftClosure G) (a : ℤ) :
    (shiftFunctor G a).obj X = shiftObj G X a := (rfl)

@[simp] theorem shiftFunctor_map_val {X Y : GradedShiftClosure G} (a : ℤ) (f : X ⟶ Y) :
    ((shiftFunctor G a).map f).val = f.val := (rfl)

instance (a : ℤ) : (shiftFunctor G a).Additive where
  map_add := rfl

instance (a : ℤ) : (shiftFunctor G a).Linear k where
  map_smul _ _ := rfl

/-- Translation by zero is the identity, naturally in the shifted object. -/
def shiftFunctorZeroIso : shiftFunctor G 0 ≅ 𝟭 (GradedShiftClosure G) :=
  NatIso.ofComponents (fun X ↦ isoMk G (Iso.refl X.obj)
    (by dsimp [shiftFunctor, shiftObj]; simpa using G.id_mem X.obj)
    (by dsimp [shiftFunctor, shiftObj]; simpa using G.id_mem X.obj)) (fun f ↦ by
      apply (forget G).map_injective
      dsimp only [shiftFunctor]
      simp only [forget_map, val_comp, isoMk_hom_val, Iso.refl_hom, Functor.id_map,
        Category.id_comp, Category.comp_id])

/-- Successive internal shifts add. -/
def shiftFunctorAddIso (a b : ℤ) :
    shiftFunctor G (a + b) ≅ shiftFunctor G a ⋙ shiftFunctor G b :=
  NatIso.ofComponents (fun X ↦ isoMk G (Iso.refl X.obj)
    (by dsimp [shiftFunctor, shiftObj]; simpa [add_assoc] using G.id_mem X.obj)
    (by dsimp [shiftFunctor, shiftObj]; simpa [add_assoc] using G.id_mem X.obj)) (fun f ↦ by
      apply (forget G).map_injective
      dsimp only [shiftFunctor]
      simp only [forget_map, val_comp, isoMk_hom_val, Iso.refl_hom, Functor.comp_map,
        Category.id_comp, Category.comp_id])

/-- The zero comparison is the identity on underlying morphisms. -/
@[simp] theorem shiftFunctorZeroIso_hom_app_val (X : GradedShiftClosure G) :
    ((shiftFunctorZeroIso G).hom.app X).val = 𝟙 X.obj := by
  simp only [shiftFunctorZeroIso, NatIso.ofComponents_hom_app, isoMk_hom_val,
    Iso.refl_hom]

@[simp] theorem shiftFunctorZeroIso_inv_app_val (X : GradedShiftClosure G) :
    ((shiftFunctorZeroIso G).inv.app X).val = 𝟙 X.obj := by
  simp only [shiftFunctorZeroIso, NatIso.ofComponents_inv_app, isoMk_inv_val, Iso.refl_inv]

/-- The addition comparison is the identity on underlying morphisms. -/
@[simp] theorem shiftFunctorAddIso_hom_app_val (X : GradedShiftClosure G) (a b : ℤ) :
    ((shiftFunctorAddIso G a b).hom.app X).val = 𝟙 X.obj := by
  simp only [shiftFunctorAddIso, NatIso.ofComponents_hom_app, isoMk_hom_val,
    Iso.refl_hom]

@[simp] theorem shiftFunctorAddIso_inv_app_val (X : GradedShiftClosure G) (a b : ℤ) :
    ((shiftFunctorAddIso G a b).inv.app X).val = 𝟙 X.obj := by
  simp only [shiftFunctorAddIso, NatIso.ofComponents_inv_app, isoMk_inv_val, Iso.refl_inv]

/-- The coherent internal shifts, expressed in Mathlib's convention `X⟦n⟧ = X{-n}`. -/
-- Its data must compute when elaborating the object types of native shifted morphisms.
@[expose, implicit_reducible]
def shiftMkCore : ShiftMkCore (GradedShiftClosure G) ℤ where
  F n := shiftFunctor G (-n)
  zero := shiftFunctorZeroIso G
  add n m := NatIso.ofComponents (fun X ↦ isoMk G (Iso.refl X.obj)
    (by
      dsimp [shiftFunctor, shiftObj]
      convert G.id_mem X.obj using 1; congr 1; omega)
    (by
      dsimp [shiftFunctor, shiftObj]
      convert G.id_mem X.obj using 1; congr 1; omega)) (fun f ↦ by
      apply (forget G).map_injective
      dsimp only [shiftFunctor]
      simp only [forget_map, val_comp, isoMk_hom_val, Iso.refl_hom, Functor.comp_map,
        Category.id_comp, Category.comp_id])
  assoc_hom_app _ _ _ _ := by
    apply (forget G).map_injective
    dsimp only [shiftFunctor]
    simp only [forget_map, val_comp, val_eqToHom, isoMk_hom_val, NatIso.ofComponents_hom_app,
      Iso.refl_hom, eqToHom_refl, Category.id_comp, Category.comp_id]
  zero_add_hom_app _ _ := by
    apply (forget G).map_injective
    dsimp only [shiftFunctor]
    simp only [forget_map, val_comp, val_eqToHom, isoMk_hom_val, isoMk_inv_val,
      shiftFunctorZeroIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Iso.refl_hom, Iso.refl_inv, eqToHom_refl,
      Category.id_comp]
  add_zero_hom_app _ _ := by
    apply (forget G).map_injective
    dsimp only [shiftFunctor]
    simp only [forget_map, val_comp, val_eqToHom, isoMk_hom_val, isoMk_inv_val,
      shiftFunctorZeroIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Iso.refl_hom, Iso.refl_inv, eqToHom_refl,
      Category.id_comp]

/-- Formal internal shifts give native integer-indexed categorical shifts. -/
instance instHasShift : HasShift (GradedShiftClosure G) ℤ := hasShiftMk _ _ (shiftMkCore G)

/-- The native shift has the opposite sign to the internal shift amount. -/
@[simp] theorem shiftFunctor_eq (n : ℤ) :
    CategoryTheory.shiftFunctor (GradedShiftClosure G) n = shiftFunctor G (-n) := (rfl)

/-- Native shifts also act identically on the underlying morphisms. -/
@[simp] theorem nativeShiftFunctor_map_val {X Y : GradedShiftClosure G} (d : ℤ) (f : X ⟶ Y) :
    ((CategoryTheory.shiftFunctor (GradedShiftClosure G) d).map f).val = f.val := (rfl)

/-- Native shifted morphisms are precisely the full homogeneous pieces of the shifted
morphism modules. This identifies degree `d` with maps into the internal shift by `-d`. -/
def shiftedHomEquiv (X Y : GradedShiftClosure G) (d : ℤ) :
    ShiftedHom X Y d ≃ₗ[k] (homGrading G X Y).piece d :=
  LinearEquiv.ofEq _ _ (by
    rw [homGrading_piece]
    congr 1
    simp only [shiftFunctor_eq, shiftFunctor_obj]
    omega)

/-- The homogeneous-piece comparison retains the underlying morphism. -/
@[simp] theorem shiftedHomEquiv_apply_val (X Y : GradedShiftClosure G) (d : ℤ)
    (f : ShiftedHom X Y d) : (shiftedHomEquiv G X Y d f).val = f.val := by
  rw [shiftedHomEquiv]
  exact LinearEquiv.coe_ofEq_apply ..

@[simp] theorem shiftedHomEquiv_symm_apply_val (X Y : GradedShiftClosure G) (d : ℤ)
    (f : (homGrading G X Y).piece d) : ((shiftedHomEquiv G X Y d).symm f).val = f.val := by
  rw [shiftedHomEquiv, LinearEquiv.ofEq_symm]
  exact LinearEquiv.coe_ofEq_apply ..

instance (d : ℤ) : (CategoryTheory.shiftFunctor (GradedShiftClosure G) d).Additive := by
  rw [shiftFunctor_eq]
  infer_instance

instance (d : ℤ) : (CategoryTheory.shiftFunctor (GradedShiftClosure G) d).Linear k := by
  rw [shiftFunctor_eq]
  infer_instance

/-- Composition of native shifted morphisms is the original unsigned composition. -/
@[simp] theorem shiftedHom_comp_val {X Y Z : GradedShiftClosure G} {p q r : ℤ}
    (f : ShiftedHom X Y p) (g : ShiftedHom Y Z q) (h : q + p = r) :
    (f.comp g h).val = f.val ≫ g.val := by
  subst r
  simp only [ShiftedHom.comp, val_comp, nativeShiftFunctor_map_val,
    shiftFunctorAdd'_eq_shiftFunctorAdd]
  rw [ShiftMkCore.shiftFunctorAdd_eq]
  simp only [shiftMkCore, NatIso.ofComponents_inv_app, isoMk_inv_val, Iso.refl_inv]
  simpa only [Category.assoc] using Category.comp_id (Y := Z.obj) (f.val ≫ g.val)

end TauCeti.GradedShiftClosure
