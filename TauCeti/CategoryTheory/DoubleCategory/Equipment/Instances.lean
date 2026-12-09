/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.CommutativeSquares
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal

/-!
# Equipment instances for commutative squares, monoidal categories, and the terminal double category

This file establishes the basic equipment characterizations and instances for the elementary
pseudo double categories:

* `TauCeti.CommSqDouble C`: every tight arrow `f` is its own companion (`CommSqDouble.companion`),
  a tight arrow admits a conjoint iff it is an isomorphism
  (`CommSqDouble.nonempty_conjoint_iff_isIso`), and `CommSqDouble C` is an equipment iff `C` is
  a groupoid (`CommSqDouble.isEquipment_iff_isGroupoid`).
* `TauCeti.MonoidalDouble C`: the one-object discrete pseudo double category of a monoidal
  category is always an equipment (`MonoidalDouble.isEquipment`).
* `Discrete PUnit`: the terminal pseudo double category is an equipment
  (`isEquipment_discretePUnit`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Commutative squares -/

namespace CommSqDouble

variable {C : Type u} [Category.{v} C]

/-- In `CommSqDouble C`, every tight arrow is its own companion. Exposed so `loose` computes to
`f`. -/
@[expose]
noncomputable def companion {a b : CommSqDouble C} (f : a ⟶ b) : Companion f where
  loose := f
  counit := (StrictDoubleCategory.commutativeSquares.cellEquiv (C := C)
    f (looseId b) f (𝟙 b)).symm ⟨by simp [looseId]⟩
  unit := (StrictDoubleCategory.commutativeSquares.cellEquiv (C := C)
    (looseId a) f (𝟙 a) f).symm ⟨by simp [looseId]⟩
  unit_vcomp_counit := Subsingleton.elim _ _
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := Subsingleton.elim _ _

@[simp]
theorem companion_loose {a b : CommSqDouble C} (f : a ⟶ b) :
    (companion f).loose = f := (rfl)

instance hasCompanions (C : Type u) [Category.{v} C] : HasCompanions (CommSqDouble C) where
  nonempty_companion f := ⟨companion f⟩

/-- In `CommSqDouble C`, a tight arrow has a conjoint iff it is an isomorphism. -/
theorem nonempty_conjoint_iff_isIso {a b : CommSqDouble C} (f : a ⟶ b) :
    Nonempty (Conjoint f) ↔ IsIso f := by
  constructor
  · rintro ⟨G⟩
    have hc : (G.loose : b.obj ⟶ a.obj) ≫ (f : a.obj ⟶ b.obj) = 𝟙 b.obj := by
      simpa [looseId] using StrictDoubleCategory.commutativeSquares.w (C := C) G.counit
    have hu : (f : a.obj ⟶ b.obj) ≫ (G.loose : b.obj ⟶ a.obj) = 𝟙 a.obj := by
      simpa [looseId] using (StrictDoubleCategory.commutativeSquares.w (C := C) G.unit).symm
    exact ⟨⟨G.loose, hu, hc⟩⟩
  · rintro ⟨⟨g, hu, hc⟩⟩
    refine ⟨{
      loose := (g : b.obj ⟶ a.obj)
      counit := (StrictDoubleCategory.commutativeSquares.cellEquiv (C := C)
        (g : b.obj ⟶ a.obj) (looseId b) (𝟙 b) f).symm
        ⟨by simpa [looseId] using hc⟩
      unit := (StrictDoubleCategory.commutativeSquares.cellEquiv (C := C)
        (looseId a) (g : b.obj ⟶ a.obj) f (𝟙 a)).symm
        ⟨by simpa [looseId] using hu.symm⟩
      unit_vcomp_counit := Subsingleton.elim _ _
      rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := Subsingleton.elim _ _ }⟩

/-- The pseudo double category of commutative squares in `C` is an equipment iff `C` is a
groupoid. -/
theorem isEquipment_iff_isGroupoid (C : Type u) [Category.{v} C] :
    IsEquipment (CommSqDouble C) ↔ IsGroupoid C := by
  rw [isEquipment_iff]
  refine ⟨fun ⟨_, _⟩ => IsGroupoid.mk fun {X Y} (f : X ⟶ Y) => ?_,
    fun _ => ⟨inferInstance, HasConjoints.mk fun {a b} f => ?_⟩⟩
  · obtain ⟨⟨g, hu, hc⟩⟩ := (nonempty_conjoint_iff_isIso (a := (⟨X⟩ : CommSqDouble C))
      (b := ⟨Y⟩) f).mp (HasConjoints.nonempty_conjoint (a := (⟨X⟩ : CommSqDouble C)) (b := ⟨Y⟩) f)
    exact ⟨⟨g, hu, hc⟩⟩
  · have hf : IsIso f := by
      obtain ⟨⟨g, hu, hc⟩⟩ := IsGroupoid.all_isIso (C := C) (f : a.obj ⟶ b.obj)
      exact ⟨⟨g, hu, hc⟩⟩
    exact (nonempty_conjoint_iff_isIso f).mpr hf

instance isEquipment (C : Type u) [Category.{v} C] [IsGroupoid C] :
    IsEquipment (CommSqDouble C) :=
  (isEquipment_iff_isGroupoid C).mpr inferInstance

end CommSqDouble

/-! ### Monoidal and terminal equipments -/

instance MonoidalDouble.isEquipment (C : Type w) [Category.{x} C] [MonoidalCategory C] :
    IsEquipment (MonoidalDouble.{u} C) :=
  IsEquipment.of_subsingleton_isThin

instance isEquipment_discretePUnit :
    IsEquipment.{u, u, w, x} (Discrete PUnit.{u + 1}) :=
  IsEquipment.of_subsingleton_isThin

end TauCeti
