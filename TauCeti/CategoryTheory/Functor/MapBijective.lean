/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Shift.CommShift

import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Yoneda
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# Bijectivity of a functor on morphisms out of retracts and biproducts

For a functor `F : C ⥤ D` and objects `X` and `Y` of `C`, consider the map
`F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)`. Its bijectivity passes from an object to its retracts,
and, for an additive functor, from the summands of a finite biproduct to the biproduct. Starting
from a single object `M`, these two steps show that `F` is fully faithful on the direct summands
of finite biproducts of copies of `M` as soon as it is bijective on morphisms out of `M`.

A contravariant functor `F : Cᵒᵖ ⥤ D` sees a morphism `Y ⟶ X` of `C` as a morphism
`op X ⟶ op Y`, so the same argument runs through morphisms *into* a biproduct. A biproduct of `C`
is not literally a biproduct of `Cᵒᵖ`, so this case gets its own statement.

Bijectivity of `F` on `X ⟶ Y` also only depends on `X` and `Y` up to isomorphism, passes to
retracts of the target, and, for a functor commuting with shifts, is unchanged by shifting both
`X` and `Y`.

For a class `Q` of objects, `F.leftMapBijective Q` is the class of the objects `X` such that `F` is
bijective on the morphisms from `X` to the objects of `Q`, and `F.rightMapBijective Q` is the class
of the objects `Y` such that `F` is bijective on the morphisms from the objects of `Q` to `Y`. Both
classes are closed under isomorphisms and retracts. The first class is closed under the colimits
that `F` preserves.

## Main definitions

* `CategoryTheory.Functor.mapAddEquivOfBijective`: an additive functor bijective on a single
  Hom group identifies it with the corresponding Hom group in the target.
* `CategoryTheory.Functor.leftMapBijective`: the objects from which `F` is bijective on
  morphisms to a given class.
* `CategoryTheory.Functor.rightMapBijective`: the objects to which `F` is bijective on morphisms
  from a given class.

## Main results

* `CategoryTheory.Functor.map_bijective_of_coequalizer`: descent to a coequalizer whose
  projection remains epic after applying the functor.

* `CategoryTheory.Functor.map_bijective_iff_of_iso`: bijectivity on morphisms `X ⟶ Y` only
  depends on `X` and `Y` up to isomorphism.
* `CategoryTheory.Functor.map_bijective_of_retract`: bijectivity on morphisms out of `Z` implies
  bijectivity on morphisms out of a retract of `Z`.
* `CategoryTheory.Functor.map_bijective_of_retract_target`: bijectivity on morphisms into `Z`
  implies bijectivity on morphisms into a retract of `Z`.
* `CategoryTheory.Functor.map_bijective_shift_iff`: for a functor commuting with shifts by a
  group, bijectivity on morphisms `X⟦a⟧ ⟶ Y⟦a⟧` is bijectivity on morphisms `X ⟶ Y`.
* `CategoryTheory.Functor.map_bijective_biproduct`: for an additive functor, bijectivity on
  morphisms out of each summand implies bijectivity on morphisms out of a finite biproduct.
* `CategoryTheory.Functor.map_bijective_op_biproduct`: the same for an additive functor out of
  `Cᵒᵖ` and morphisms into a finite biproduct of `C`.
* `CategoryTheory.Functor.leftMapBijective_isClosedUnderColimitsOfShape`: the closure of
  `F.leftMapBijective Q` under the colimits that `F` preserves.
-/

public section

namespace CategoryTheory.Functor

open Limits Opposite

universe v₁ v₂

variable {C D : Type*} [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D)

/-- Bijectivity on maps out of `V` descends to a coequalizer of `d₁ d₂ : U ⟶ V` if `F` is
injective on maps out of `U` into the same target and maps the projection to an epimorphism. -/
theorem map_bijective_of_coequalizer {U V X Y : C} {d₁ d₂ : U ⟶ V} {p : V ⟶ X}
    {w : d₁ ≫ p = d₂ ≫ p} (hp : IsColimit (Cofork.ofπ p w)) [Epi (F.map p)]
    (hU : Function.Injective (F.map : (U ⟶ Y) → _))
    (hV : Function.Bijective (F.map : (V ⟶ Y) → _)) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have : Epi p := epi_of_isColimit_cofork hp
  constructor
  · intro f g e
    apply (cancel_epi p).1
    apply hV.1
    rw [Functor.map_comp, Functor.map_comp, e]
  · intro φ
    obtain ⟨f, hf⟩ := hV.2 (F.map p ≫ φ)
    have hdf : d₁ ≫ f = d₂ ≫ f := by
      apply hU
      rw [F.map_comp, F.map_comp, hf, ← Category.assoc, ← F.map_comp, w,
        F.map_comp, Category.assoc]
    obtain ⟨g, hg⟩ := Cofork.IsColimit.desc' hp f hdf
    -- The cofork projection is p by definition.
    have hg : p ≫ g = f := hg
    refine ⟨g, (cancel_epi (F.map p)).1 ?_⟩
    rw [← F.map_comp, hg, hf]

/-- Bijectivity of a functor on morphisms `X ⟶ Y` only depends on `X` and `Y` up to
isomorphism. -/
theorem map_bijective_iff_of_iso {X X' Y Y' : C} (α : X ≅ X') (β : Y ≅ Y') :
    Function.Bijective (F.map : (X' ⟶ Y') → (F.obj X' ⟶ F.obj Y')) ↔
      Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  have h : (F.map : (X' ⟶ Y') → _) ∘ α.homCongr β =
      (F.mapIso α).homCongr (F.mapIso β) ∘ F.map :=
    funext (F.map_homCongr α β)
  rw [← Function.Bijective.of_comp_iff _ (α.homCongr β).bijective, h,
    Function.Bijective.of_comp_iff' ((F.mapIso α).homCongr (F.mapIso β)).bijective]

/-- If `F` is bijective on morphisms `Z ⟶ Y`, then it is bijective on morphisms `X ⟶ Y` for every
retract `X` of `Z`. -/
theorem map_bijective_of_retract {X Z Y : C} (h : Retract X Z)
    (hZ : Function.Bijective (F.map : (Z ⟶ Y) → (F.obj Z ⟶ F.obj Y))) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  refine ⟨fun g g' hg ↦ ?_, fun φ ↦ ?_⟩
  · have : h.r ≫ g = h.r ≫ g' := hZ.1 (by rw [F.map_comp, F.map_comp, hg])
    simpa using h.i ≫= this
  · obtain ⟨k, hk⟩ := hZ.2 (F.map h.r ≫ φ)
    refine ⟨h.i ≫ k, ?_⟩
    rw [F.map_comp, hk, ← Category.assoc, ← F.map_comp, h.retract, F.map_id, Category.id_comp]

/-- If `F` is bijective on morphisms `X ⟶ Z`, then it is bijective on morphisms `X ⟶ Y` for every
retract `Y` of `Z`. -/
theorem map_bijective_of_retract_target {X Y Z : C} (h : Retract Y Z)
    (hZ : Function.Bijective (F.map : (X ⟶ Z) → (F.obj X ⟶ F.obj Z))) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  refine ⟨fun g g' hg ↦ ?_, fun φ ↦ ?_⟩
  · have : g ≫ h.i = g' ≫ h.i := hZ.1 (by rw [F.map_comp, F.map_comp, hg])
    simpa using this =≫ h.r
  · obtain ⟨k, hk⟩ := hZ.2 (φ ≫ F.map h.i)
    refine ⟨k ≫ h.r, ?_⟩
    rw [F.map_comp, hk, Category.assoc, ← F.map_comp, h.retract, F.map_id, Category.comp_id]

/-- A functor commuting with the shifts by a group is bijective on morphisms `X⟦a⟧ ⟶ Y⟦a⟧`
exactly when it is bijective on morphisms `X ⟶ Y`. -/
theorem map_bijective_shift_iff {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A]
    [F.CommShift A] (X Y : C) (a : A) :
    Function.Bijective (F.map : (X⟦a⟧ ⟶ Y⟦a⟧) → (F.obj (X⟦a⟧) ⟶ F.obj (Y⟦a⟧))) ↔
      Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  let e := ((F.commShiftIso a).app X).symm.homCongr ((F.commShiftIso a).app Y).symm
  have h : (F.map : (X⟦a⟧ ⟶ Y⟦a⟧) → _) ∘ (shiftFunctor C a).map =
      e ∘ (shiftFunctor D a).map ∘ F.map := by
    funext f
    simp [e, Iso.homCongr_apply]
  rw [← Function.Bijective.of_comp_iff _
      ((FullyFaithful.ofFullyFaithful (shiftFunctor C a)).map_bijective X Y), h,
    Function.Bijective.of_comp_iff' e.bijective,
    Function.Bijective.of_comp_iff'
      ((FullyFaithful.ofFullyFaithful (shiftFunctor D a)).map_bijective _ _)]

section

variable [Preadditive C] [Preadditive D] [F.Additive] {X Y : C}

/-- An additive functor bijective on morphisms from `X` to `Y` induces an additive equivalence
of these Hom groups. No condition on the other Hom groups is required. -/
noncomputable def mapAddEquivOfBijective
    (hb : Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) :
    (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) :=
  AddEquiv.ofBijective F.mapAddHom (by rwa [coe_mapAddHom])

@[simp]
theorem mapAddEquivOfBijective_apply
    (hb : Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) (f : X ⟶ Y) :
    F.mapAddEquivOfBijective hb f = F.map f := by
  rw [mapAddEquivOfBijective, AddEquiv.ofBijective_apply, mapAddHom_apply]

@[simp]
theorem map_mapAddEquivOfBijective_symm_apply
    (hb : Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) (g : F.obj X ⟶ F.obj Y) :
    F.map ((F.mapAddEquivOfBijective hb).symm g) = g := by
  rw [← F.mapAddEquivOfBijective_apply hb, AddEquiv.apply_symm_apply]

end

/-- If an additive functor `F` is bijective on morphisms `f j ⟶ Y` for every summand `f j` of a
finite biproduct, then it is bijective on morphisms `⨁ f ⟶ Y`. -/
theorem map_bijective_biproduct [Preadditive C] [Preadditive D] [F.Additive] {J : Type*}
    [Finite J] (f : J → C) [HasBiproduct f] {Y : C}
    (h : ∀ j, Function.Bijective (F.map : (f j ⟶ Y) → (F.obj (f j) ⟶ F.obj Y))) :
    Function.Bijective (F.map : (⨁ f ⟶ Y) → (F.obj (⨁ f) ⟶ F.obj Y)) := by
  have := Fintype.ofFinite J
  refine ⟨fun g g' hg ↦ biproduct.hom_ext' _ _ fun j ↦ (h j).1 ?_, fun φ ↦ ?_⟩
  · rw [F.map_comp, F.map_comp, hg]
  · choose k hk using fun j ↦ (h j).2 (F.map (biproduct.ι f j) ≫ φ)
    refine ⟨biproduct.desc k, ?_⟩
    calc F.map (biproduct.desc k)
        = ∑ j, F.map (biproduct.π f j ≫ biproduct.ι f j) ≫ φ := by
          rw [biproduct.desc_eq, F.map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [F.map_comp, hk, F.map_comp, Category.assoc]
      _ = φ := by
          rw [← Preadditive.sum_comp, ← F.map_sum, biproduct.total, F.map_id, Category.id_comp]

/-- If an additive functor `F : Cᵒᵖ ⥤ D` is bijective on morphisms `op (f j) ⟶ op Y` for every
summand `f j` of a finite biproduct of `C`, then it is bijective on morphisms `op (⨁ f) ⟶ op Y`,
that is on the morphisms `Y ⟶ ⨁ f` into the biproduct. -/
theorem map_bijective_op_biproduct [Preadditive C] [Preadditive D] (F : Cᵒᵖ ⥤ D) [F.Additive]
    {J : Type*} [Finite J] (f : J → C) [HasBiproduct f] {Y : C}
    (h : ∀ j, Function.Bijective
      (F.map : (op (f j) ⟶ op Y) → (F.obj (op (f j)) ⟶ F.obj (op Y)))) :
    Function.Bijective (F.map : (op (⨁ f) ⟶ op Y) → (F.obj (op (⨁ f)) ⟶ F.obj (op Y))) := by
  have := Fintype.ofFinite J
  refine ⟨fun g g' hg ↦ Quiver.Hom.unop_inj (biproduct.hom_ext _ _ fun j ↦
    Quiver.Hom.op_inj ((h j).1 ?_)), fun φ ↦ ?_⟩
  · simp only [op_comp, Quiver.Hom.op_unop, F.map_comp, hg]
  · choose k hk using fun j ↦ (h j).2 (F.map (biproduct.π f j).op ≫ φ)
    refine ⟨(biproduct.lift fun j ↦ (k j).unop).op, ?_⟩
    calc F.map (biproduct.lift fun j ↦ (k j).unop).op
        = ∑ j, F.map (biproduct.π f j ≫ biproduct.ι f j).op ≫ φ := by
          rw [biproduct.lift_eq, op_sum, F.map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hk]
      _ = φ := by
          rw [← Preadditive.sum_comp, ← F.map_sum, ← op_sum, biproduct.total]
          simp

/-! ### The classes of objects on which a functor is bijective -/

/-- The objects `X` such that `F` is bijective on morphisms from `X` to every object of `Q`. -/
def leftMapBijective (Q : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∀ Y, Q Y → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))

/-- The objects `Y` such that `F` is bijective on morphisms from every object of `Q` to `Y`. -/
def rightMapBijective (Q : ObjectProperty C) : ObjectProperty C :=
  fun Y ↦ ∀ X, Q X → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))

variable {F} in
/-- An object lies in `F.leftMapBijective Q` when `F` is bijective on morphisms from it to every
object of `Q`. -/
theorem leftMapBijective_iff {Q : ObjectProperty C} {X : C} :
    F.leftMapBijective Q X ↔
      ∀ Y, Q Y → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  Iff.rfl

variable {F} in
/-- An object lies in `F.rightMapBijective Q` when `F` is bijective on morphisms from every object
of `Q` to it. -/
theorem rightMapBijective_iff {Q : ObjectProperty C} {Y : C} :
    F.rightMapBijective Q Y ↔
      ∀ X, Q X → Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  Iff.rfl

variable (Q : ObjectProperty C)

instance : (F.leftMapBijective Q).IsClosedUnderIsomorphisms where
  of_iso e hX Y hY := (F.map_bijective_iff_of_iso e (Iso.refl Y)).2 (hX Y hY)

instance : (F.rightMapBijective Q).IsClosedUnderIsomorphisms where
  of_iso e hY X hX := (F.map_bijective_iff_of_iso (Iso.refl X) e).2 (hY X hX)

instance : (F.leftMapBijective Q).IsStableUnderRetracts where
  of_retract r hX' Y hY := F.map_bijective_of_retract r (hX' Y hY)

instance : (F.rightMapBijective Q).IsStableUnderRetracts where
  of_retract r hY' X hX := F.map_bijective_of_retract_target r (hY' X hX)

/-- If `F` preserves the colimits of shape `J`, then the objects `X` such that `F` is bijective on
the morphisms from `X` to the objects of `Q` are closed under the colimits of shape `J`. -/
theorem leftMapBijective_isClosedUnderColimitsOfShape (J : Type*)
    [Category* J] [PreservesColimitsOfShape J F] :
    (F.leftMapBijective Q).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    refine leftMapBijective_iff.mpr fun Y hY ↦ ?_
    have : PreservesColimitsOfShape Jᵒᵖᵒᵖ F :=
      preservesColimitsOfShape_of_equiv (opOpEquivalence J).symm F
    have := preservesLimitsOfShape_op Jᵒᵖ F
    have := preservesColimitsOfShape_rightOp J (uliftYoneda.{v₂}.obj Y)
    have := preservesColimitsOfShape_rightOp J (F.op ⋙ uliftYoneda.{v₁}.obj (F.obj Y))
    let α := NatTrans.rightOp (uliftYonedaMap.{0} F Y)
    -- Up to universe lifts, the component of `α` at `Z` is `F.map` on the morphisms `Z ⟶ Y`.
    have hα (Z : C) : IsIso (α.app Z) ↔
        Function.Bijective (F.map : (Z ⟶ Y) → (F.obj Z ⟶ F.obj Y)) :=
      (isIso_op_iff _).trans ((CategoryTheory.isIso_iff_bijective _).trans ULift.map_bijective)
    exact (hα X).1 (TauCeti.isIso_app_coconePt_of_forall_isIso_app α h.isColimit fun j ↦
      (hα _).2 (leftMapBijective_iff.mp (h.prop_diag_obj j) Y hY))

section zero

open Limits ZeroObject

variable [HasZeroObject C] [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]

instance : (F.leftMapBijective Q).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, leftMapBijective_iff.mpr fun _ _ ↦
    ⟨fun _ _ _ ↦ (isZero_zero C).eq_of_src _ _,
      fun _ ↦ ⟨0, (F.map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩⟩

instance : (F.rightMapBijective Q).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, rightMapBijective_iff.mpr fun _ _ ↦
    ⟨fun _ _ _ ↦ (isZero_zero C).eq_of_tgt _ _,
      fun _ ↦ ⟨0, (F.map_isZero (isZero_zero C)).eq_of_tgt _ _⟩⟩⟩

end zero

/-! ### Shifts -/

section shift

variable {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A]
variable [F.CommShift A] [Q.IsStableUnderShift A]

instance : (F.leftMapBijective Q).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun X hX ↦ by
    refine ((F.leftMapBijective Q).prop_shift_iff _ _).2 (leftMapBijective_iff.mpr ?_)
    intro Y hY
    have hY' : Q (Y⟦-a⟧) := (Q.prop_shift_iff _ _).1 (Q.le_shift (-a) Y hY)
    exact (F.map_bijective_iff_of_iso (Iso.refl _)
      ((shiftFunctorCompIsoId C (-a) a (neg_add_cancel a)).app Y)).2
        ((F.map_bijective_shift_iff X _ a).2 (leftMapBijective_iff.mp hX _ hY'))⟩

instance : (F.rightMapBijective Q).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun Y hY ↦ by
    refine ((F.rightMapBijective Q).prop_shift_iff _ _).2 (rightMapBijective_iff.mpr ?_)
    intro X hX
    have hX' : Q (X⟦-a⟧) := (Q.prop_shift_iff _ _).1 (Q.le_shift (-a) X hX)
    exact (F.map_bijective_iff_of_iso
      ((shiftFunctorCompIsoId C (-a) a (neg_add_cancel a)).app X) (Iso.refl _)).2
        ((F.map_bijective_shift_iff _ Y a).2 (rightMapBijective_iff.mp hY _ hX'))⟩

end shift

end CategoryTheory.Functor
