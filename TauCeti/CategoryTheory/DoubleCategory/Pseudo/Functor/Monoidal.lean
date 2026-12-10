/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Lax monoidal functors as lax double functors

A lax monoidal functor gives a lax double functor between the associated monoidal double
categories. Conversely, evaluation at the unique tight object recovers a lax monoidal functor.
These constructions are inverse, including the unit and tensor comparison morphisms.

The tight category must be discrete: this identifies the cells with ordinary morphisms of the
monoidal category, so no additional action on cells with nonidentity tight frames is needed.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §2 and Definition 6.1.
-/

public section

universe u₁ u₂ v₁ v₂ w₁ w₂

open CategoryTheory MonoidalCategory
open TauCeti PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {C : Type w₁} [Category.{v₁} C] [MonoidalCategory C]
  {E : Type w₂} [Category.{v₂} E] [MonoidalCategory E]

namespace CategoryTheory.LaxMonoidalFunctor

/-- Regard a lax monoidal functor as a lax double functor on monoidal double categories. -/
-- Exposed so loose-arrow and cell types compute to the monoidal functor's objects and morphisms.
@[expose]
def toLaxDoubleFunctor (F : LaxMonoidalFunctor C E) :
    LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) where
  toFunctor := (Functor.const _).obj (MonoidalDouble.star E)
  mapLoose m := F.obj m
  mapCell α := F.toFunctor.map α
  mapCell_id m := by simp
  mapCell_vcomp α β _ _ := F.toFunctor.map_comp α β
  mapUnit _ := Functor.LaxMonoidal.ε F.toFunctor
  mapComp m n := Functor.LaxMonoidal.μ F.toFunctor m n
  mapUnit_naturality _ := by
    simp only [MonoidalDouble.unitCell_def, MonoidalDouble.vcomp_def]
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (fun α ↦ Functor.LaxMonoidal.ε F.toFunctor ≫ α)
        (F.toFunctor.map_id (𝟙_ C)).symm))
  mapComp_naturality α β := Functor.LaxMonoidal.μ_natural F.toFunctor α β
  mapComp_assoc m n p := by
    simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def, MonoidalDouble.cast_cell,
      MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
      MonoidalDouble.associator_def, tensorHom_id, id_tensorHom]
    exact Functor.LaxMonoidal.associativity F.toFunctor m n p
  mapUnit_left m := by
    simp only [Globular.comp_def, Globular.whiskerRight_def,
      PrelaxDoubleFunctor.mapGlobular_def, MonoidalDouble.cast_cell,
      MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
      MonoidalDouble.leftUnitor_def, tensorHom_id]
    exact (Functor.LaxMonoidal.left_unitality F.toFunctor m).symm
  mapUnit_right m := by
    simp only [Globular.comp_def, Globular.whiskerLeft_def,
      PrelaxDoubleFunctor.mapGlobular_def, MonoidalDouble.cast_cell,
      MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
      MonoidalDouble.rightUnitor_def, id_tensorHom]
    exact (Functor.LaxMonoidal.right_unitality F.toFunctor m).symm

@[simp]
theorem toLaxDoubleFunctor_obj (F : LaxMonoidalFunctor C E) (a : MonoidalDouble.{u₁} C) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).obj a = MonoidalDouble.star E := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapLoose (F : LaxMonoidalFunctor C E)
    {a b : MonoidalDouble.{u₁} C} (m : Loose a b) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapLoose m = F.obj m := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapCell (F : LaxMonoidalFunctor C E)
    {a b c d : MonoidalDouble.{u₁} C} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapCell α = F.toFunctor.map α := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapUnit (F : LaxMonoidalFunctor C E) (a : MonoidalDouble.{u₁} C) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapUnit a =
      Functor.LaxMonoidal.ε F.toFunctor := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapComp (F : LaxMonoidalFunctor C E)
    {a b c : MonoidalDouble.{u₁} C} (m : Loose a b) (n : Loose b c) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapComp m n =
      Functor.LaxMonoidal.μ F.toFunctor m n := (rfl)

end CategoryTheory.LaxMonoidalFunctor

namespace TauCeti.LaxDoubleFunctor

variable (F : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))

/-- Evaluate a lax double functor at the unique tight object to recover its loose functor. -/
-- Exposed so the types of the monoidal comparisons compute to the loose-arrow images.
@[expose]
def monoidalFunctor : C ⥤ E where
  obj m := F.mapLoose (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m
  map α := F.mapCell (f := 𝟙 (MonoidalDouble.star C)) (g := 𝟙 (MonoidalDouble.star C)) α
  map_id m := by
    simpa only [MonoidalDouble.cellId_def, MonoidalDouble.cast_cell] using F.mapCell_id m
  map_comp α β := F.mapCell_vcomp α β rfl rfl

@[simp]
theorem monoidalFunctor_obj (m : C) :
    F.monoidalFunctor.obj m =
      F.mapLoose (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m := (rfl)

@[simp]
theorem monoidalFunctor_map {m n : C} (α : m ⟶ n) :
    F.monoidalFunctor.map α =
      F.mapCell (f := 𝟙 (MonoidalDouble.star C)) (g := 𝟙 (MonoidalDouble.star C)) α := (rfl)

/-- The unit and composition comparisons make the recovered functor lax monoidal. -/
-- Exposed so the reconstructed bundled functor computes in dependent transformation types.
@[expose, instance_reducible]
def monoidalFunctorLaxMonoidal : F.monoidalFunctor.LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (F.mapUnit (MonoidalDouble.star C))
    (fun m n ↦ F.mapComp (a := MonoidalDouble.star C) (b := MonoidalDouble.star C)
      (c := MonoidalDouble.star C) m n)
    (fun α β ↦ F.mapComp_naturality α β)
    (fun m n p ↦ by
      have h := F.mapComp_assoc (a := MonoidalDouble.star C) (b := MonoidalDouble.star C)
        (c := MonoidalDouble.star C) (d := MonoidalDouble.star C) m n p
      simp only [Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
        PrelaxDoubleFunctor.mapGlobular_def, MonoidalDouble.cast_cell,
        MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
        MonoidalDouble.associator_def] at h
      exact h)
    (fun m ↦ by
      have h := F.mapUnit_left (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m
      simp only [Globular.comp_def, Globular.whiskerRight_def,
        PrelaxDoubleFunctor.mapGlobular_def, MonoidalDouble.cast_cell,
        MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
        MonoidalDouble.leftUnitor_def] at h
      exact h.symm)
    (fun m ↦ by
      have h := F.mapUnit_right (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m
      simp only [Globular.comp_def, Globular.whiskerLeft_def,
        PrelaxDoubleFunctor.mapGlobular_def, MonoidalDouble.cast_cell,
        MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def,
        MonoidalDouble.rightUnitor_def] at h
      exact h.symm)

/-- Recover a bundled lax monoidal functor from a lax double functor of monoidal doubles. -/
-- Exposed so its underlying functor and comparison data compute in transformation types.
@[expose]
def toLaxMonoidalFunctor : LaxMonoidalFunctor C E where
  toFunctor := F.monoidalFunctor
  laxMonoidal := F.monoidalFunctorLaxMonoidal

@[simp]
theorem toLaxMonoidalFunctor_toFunctor : F.toLaxMonoidalFunctor.toFunctor = F.monoidalFunctor :=
  (rfl)

@[simp]
theorem toLaxMonoidalFunctor_ε :
    Functor.LaxMonoidal.ε F.toLaxMonoidalFunctor.toFunctor = F.mapUnit (MonoidalDouble.star C) :=
  (rfl)

@[simp]
theorem toLaxMonoidalFunctor_μ (m n : C) :
    Functor.LaxMonoidal.μ F.toLaxMonoidalFunctor.toFunctor m n =
      F.mapComp (a := MonoidalDouble.star C) (b := MonoidalDouble.star C)
        (c := MonoidalDouble.star C) m n := (rfl)

end TauCeti.LaxDoubleFunctor

namespace CategoryTheory.LaxMonoidalFunctor

/-- Passing to monoidal double categories and back recovers the entire lax monoidal functor. -/
@[simp]
theorem toLaxDoubleFunctor_toLaxMonoidalFunctor (F : LaxMonoidalFunctor C E) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).toLaxMonoidalFunctor = F := by
  cases F
  rfl

end CategoryTheory.LaxMonoidalFunctor

namespace TauCeti.LaxDoubleFunctor

/-- Recovering the monoidal functor loses no data, since all tight objects and frames are unique. -/
@[simp]
theorem toLaxMonoidalFunctor_toLaxDoubleFunctor
    (F : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) :
    F.toLaxMonoidalFunctor.toLaxDoubleFunctor = F := by
  apply LaxDoubleFunctor.hext
  · apply PrelaxDoubleFunctor.hext
    · apply Functor.hext
      · intro a
        exact Subsingleton.elim _ _
      · intro a b f
        exact heq_of_eq (Subsingleton.elim _ _)
    · intro a b m
      obtain rfl := Unique.eq_default a
      obtain rfl := Unique.eq_default b
      exact HEq.rfl
    · intro a b c d m n f g α
      obtain rfl := Unique.eq_default a
      obtain rfl := Unique.eq_default b
      obtain rfl := Unique.eq_default c
      obtain rfl := Unique.eq_default d
      obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
      obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
      exact HEq.rfl
  · intro a
    obtain rfl := Unique.eq_default a
    exact HEq.rfl
  · intro a b c m n
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    obtain rfl := Unique.eq_default c
    exact HEq.rfl

end TauCeti.LaxDoubleFunctor
