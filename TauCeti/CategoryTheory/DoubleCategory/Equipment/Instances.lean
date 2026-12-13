/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.CommutativeSquares
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Monoidal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp

/-!
# Equipment instances for commutative squares, monoidal categories, and the terminal double category

This file establishes the basic equipment characterizations and instances for the elementary
pseudo double categories:

* `TauCeti.CommSqDouble C`: every tight arrow `f` is its own companion (`CommSqDouble.companion`),
  a tight arrow admits a conjoint iff it is an isomorphism
  (`CommSqDouble.nonempty_conjoint_iff_isIso`), and `CommSqDouble C` is an equipment iff `C` is
  a groupoid (`CommSqDouble.isEquipment_iff_isGroupoid`).
* `TauCeti.MonoidalDouble C`: the one-object discrete pseudo double category of a monoidal
  category is always an equipment (`MonoidalDouble.isEquipment`), and any companion or conjoint of
  `𝟙 (MonoidalDouble.star C)` has loose arrow isomorphic to `𝟙_ C`
  (`Companion.nonempty_loose_iso_tensorUnit`, `Conjoint.nonempty_loose_iso_tensorUnit`).
  Consequently, an internal monoid `A : Mon C` whose underlying object is not isomorphic to
  `𝟙_ C` yields a non-normal lax double functor failing to preserve the unit companion and conjoint
  (`CategoryTheory.Mon.not_exists_companion_mapLoose_looseId`,
  `CategoryTheory.Mon.not_exists_conjoint_mapLoose_looseId`).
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
    f (looseId b) f (𝟙 b)).symm ⟨by simp⟩
  unit := (StrictDoubleCategory.commutativeSquares.cellEquiv (C := C)
    (looseId a) f (𝟙 a) f).symm ⟨by simp⟩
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
      simpa using StrictDoubleCategory.commutativeSquares.w (C := C) G.counit
    have hu : (f : a.obj ⟶ b.obj) ≫ (G.loose : b.obj ⟶ a.obj) = 𝟙 a.obj := by
      simpa using (StrictDoubleCategory.commutativeSquares.w (C := C) G.unit).symm
    exact (isIso_iff f).mpr ⟨⟨G.loose, hu, hc⟩⟩
  · intro _
    exact ⟨(companion (inv f)).toConjointInv (asIso f).symm⟩

/-- The pseudo double category of commutative squares in `C` is an equipment iff `C` is a
groupoid. -/
theorem isEquipment_iff_isGroupoid (C : Type u) [Category.{v} C] :
    IsEquipment (CommSqDouble C) ↔ IsGroupoid C := by
  rw [isEquipment_iff]
  refine ⟨fun ⟨_, _⟩ => IsGroupoid.mk fun {X Y} (f : X ⟶ Y) => ?_,
    fun _ => ⟨inferInstance, HasConjoints.mk fun {a b} f => ?_⟩⟩
  · exact (isIso_iff (a := (⟨X⟩ : CommSqDouble C)) (b := ⟨Y⟩) f).mp
      ((nonempty_conjoint_iff_isIso (a := (⟨X⟩ : CommSqDouble C)) (b := ⟨Y⟩) f).mp
        (HasConjoints.nonempty_conjoint (a := (⟨X⟩ : CommSqDouble C)) (b := ⟨Y⟩) f))
  · exact (nonempty_conjoint_iff_isIso f).mpr
      ((isIso_iff f).mpr (IsGroupoid.all_isIso (C := C) (f : a.obj ⟶ b.obj)))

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

section MonoidalDoubleObstruction

open MonoidalCategory

variable {C : Type w} [Category.{x} C] [MonoidalCategory C]

/-- Any companion of `𝟙 (MonoidalDouble.star C)` in `MonoidalDouble C` has underlying object
isomorphic to `𝟙_ C`. -/
theorem Companion.nonempty_loose_iso_tensorUnit
    (F : Companion (𝟙 (MonoidalDouble.star.{u} C))) :
    Nonempty (F.loose ≅ 𝟙_ C) :=
  ⟨MonoidalDouble.cellIsoToIso (F.uniqueUpToIso (Companion.id (MonoidalDouble.star.{u} C)))⟩

/-- Any conjoint of `𝟙 (MonoidalDouble.star C)` in `MonoidalDouble C` has underlying object
isomorphic to `𝟙_ C`. -/
theorem Conjoint.nonempty_loose_iso_tensorUnit
    (F : Conjoint (𝟙 (MonoidalDouble.star.{u} C))) :
    Nonempty (F.loose ≅ 𝟙_ C) :=
  ⟨MonoidalDouble.cellIsoToIso (F.uniqueUpToIso (Conjoint.id (MonoidalDouble.star.{u} C)))⟩

end MonoidalDoubleObstruction

end TauCeti

namespace CategoryTheory.Mon

open TauCeti PseudoDoubleCategoryStruct MonoidalCategory
open scoped PseudoDoubleCategoryStruct

universe u₁ u₂ v₁ w₁ w₂

variable {C : Type w₁} [Category.{v₁} C] [MonoidalCategory C]

/-- If `A.X` is not isomorphic to `𝟙_ C`, no companion of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `A.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_companion_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{u₂} C)),
      F.loose = (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapLoose
        (looseId (MonoidalDouble.star.{u₁} (Discrete PUnit.{w₂ + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := Companion.nonempty_loose_iso_tensorUnit F
  rw [toLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

/-- If `A.X` is not isomorphic to `𝟙_ C`, no conjoint of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `A.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_conjoint_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{u₂} C)),
      F.loose = (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapLoose
        (looseId (MonoidalDouble.star.{u₁} (Discrete PUnit.{w₂ + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := Conjoint.nonempty_loose_iso_tensorUnit F
  rw [toLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

end CategoryTheory.Mon
