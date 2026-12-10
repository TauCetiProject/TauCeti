/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Monoidal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Lax

/-!
# Monoidal natural transformations as tight transformations

The correspondence between lax monoidal functors and lax double functors on monoidal double
categories extends to their morphisms. Monoidal natural transformations correspond to tight
transformations, whose tight components are forced by the discrete one-object tight category.
The resulting categories of functors are isomorphic.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Definitions 6.1 and 6.15 and Proposition 6.17.
-/

public section

universe u₁ u₂ v₁ v₂ w₁ w₂

open CategoryTheory MonoidalCategory
open TauCeti PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {C : Type w₁} [Category.{v₁} C] [MonoidalCategory C]
  {E : Type w₂} [Category.{v₂} E] [MonoidalCategory E]

namespace CategoryTheory.LaxMonoidalFunctor.Hom

/-- A monoidal natural transformation gives a tight transformation of monoidal doubles. -/
def toLaxTightTrans {F G : LaxMonoidalFunctor C E} (τ : F ⟶ G) :
    LaxTightTrans
      (F.toLaxDoubleFunctor : LaxDoubleFunctor
        (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) G.toLaxDoubleFunctor where
  app _ := 𝟙 (MonoidalDouble.star E)
  naturality {_ _} _ := Subsingleton.elim _ _
  appLoose m := τ.hom.app m
  naturality_cell α := τ.hom.naturality α
  mapUnit_compat _ := by
    simp only [MonoidalDouble.vcomp_def, MonoidalDouble.unitCell_def]
    exact (NatTrans.IsMonoidal.unit (τ := τ.hom)).trans (Category.id_comp _).symm
  mapComp_compat m n := NatTrans.IsMonoidal.tensor m n

@[simp]
theorem toLaxTightTrans_app {F G : LaxMonoidalFunctor C E} (τ : F ⟶ G)
    (a : MonoidalDouble.{u₁} C) :
    (τ.toLaxTightTrans : LaxTightTrans
      (F.toLaxDoubleFunctor : LaxDoubleFunctor
        (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) G.toLaxDoubleFunctor).app a =
      𝟙 (MonoidalDouble.star E) := (rfl)

@[simp]
theorem toLaxTightTrans_appLoose {F G : LaxMonoidalFunctor C E} (τ : F ⟶ G)
    {a b : MonoidalDouble.{u₁} C} (m : Loose a b) :
    (τ.toLaxTightTrans : LaxTightTrans
      (F.toLaxDoubleFunctor : LaxDoubleFunctor
        (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) G.toLaxDoubleFunctor).appLoose m =
      τ.hom.app m := (rfl)

end CategoryTheory.LaxMonoidalFunctor.Hom

namespace TauCeti.LaxTightTrans

variable {F G : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)}

/-- Recover a monoidal natural transformation from a tight transformation of monoidal doubles. -/
def toMonoidalHom (τ : F ⟶ G) : F.toLaxMonoidalFunctor ⟶ G.toLaxMonoidalFunctor where
  hom :=
    { app m := τ.appLoose (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m
      naturality {_ _} α := τ.naturality_cell
        (f := 𝟙 (MonoidalDouble.star C)) (g := 𝟙 (MonoidalDouble.star C)) α }
  isMonoidal :=
    { unit := by
        rw [F.toLaxMonoidalFunctor_ε, G.toLaxMonoidalFunctor_ε]
        have h := τ.mapUnit_compat (MonoidalDouble.star C)
        simp only [MonoidalDouble.vcomp_def, MonoidalDouble.unitCell_def] at h
        exact h.trans (Category.id_comp _)
      tensor m n := by
        rw [F.toLaxMonoidalFunctor_μ, G.toLaxMonoidalFunctor_μ]
        have h := τ.mapComp_compat (a := MonoidalDouble.star C) (b := MonoidalDouble.star C)
          (c := MonoidalDouble.star C) m n
        simp only [MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def] at h
        exact h }

@[simp]
theorem toMonoidalHom_app (τ : F ⟶ G) (m : C) :
    τ.toMonoidalHom.hom.app m =
      τ.appLoose (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m := (rfl)

end TauCeti.LaxTightTrans

namespace TauCeti.MonoidalDouble

/-- The functor from lax monoidal functors to lax double functors of monoidal doubles. -/
-- Exposed so morphism types use the stated double functors without equality transports.
@[expose]
def laxFunctor : LaxMonoidalFunctor C E ⥤
    LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) where
  obj := LaxMonoidalFunctor.toLaxDoubleFunctor
  map := LaxMonoidalFunctor.Hom.toLaxTightTrans
  map_id F := by
    refine LaxTightTrans.ext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro a b m
    simp only [cast_cell]
    rfl
  map_comp τ σ := by
    refine LaxTightTrans.ext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro a b m
    simp only [cast_cell]
    rfl

/-- Evaluation at the unique tight object, on functors and transformations. -/
-- Exposed so morphism types compute to the recovered bundled monoidal functors.
@[expose]
def laxFunctorInverse :
    LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) ⥤
      LaxMonoidalFunctor C E where
  obj := LaxDoubleFunctor.toLaxMonoidalFunctor
  map := LaxTightTrans.toMonoidalHom
  map_id F := by
    apply LaxMonoidalFunctor.hom_ext
    apply NatTrans.ext
    funext m
    rfl
  map_comp τ σ := by
    apply LaxMonoidalFunctor.hom_ext
    apply NatTrans.ext
    funext m
    rfl

@[simp]
theorem laxFunctor_obj (F : LaxMonoidalFunctor C E) :
    (laxFunctor : LaxMonoidalFunctor C E ⥤ LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).obj F = F.toLaxDoubleFunctor := (rfl)

@[simp]
theorem laxFunctor_map {F G : LaxMonoidalFunctor C E} (τ : F ⟶ G) :
    (laxFunctor : LaxMonoidalFunctor C E ⥤ LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).map τ = τ.toLaxTightTrans := (rfl)

@[simp]
theorem laxFunctorInverse_obj
    (F : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) :
    laxFunctorInverse.obj F = F.toLaxMonoidalFunctor := (rfl)

@[simp]
theorem laxFunctorInverse_map
    {F G : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)} (τ : F ⟶ G) :
    laxFunctorInverse.map τ = τ.toMonoidalHom := (rfl)

/-- The monoidal round trip is the identity on functors and natural transformations. -/
@[simp]
theorem laxFunctor_comp_inverse :
    (laxFunctor : LaxMonoidalFunctor C E ⥤ LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) ⋙ laxFunctorInverse = 𝟭 _ := by
  refine Functor.hext
    (fun F ↦ LaxMonoidalFunctor.toLaxDoubleFunctor_toLaxMonoidalFunctor F) ?_
  intro F G τ
  apply heq_of_eq
  apply LaxMonoidalFunctor.hom_ext
  rfl

/-- Evaluation followed by the double construction is the identity, including transformations. -/
@[simp]
theorem laxFunctorInverse_comp :
    (laxFunctorInverse : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) ⥤ LaxMonoidalFunctor C E) ⋙ laxFunctor =
      𝟭 _ := by
  refine Functor.ext (fun F ↦ F.toLaxMonoidalFunctor_toLaxDoubleFunctor) ?_
  intro F G τ
  apply LaxTightTrans.ext_toPrelax
  simp only [LaxTightTrans.comp_toPrelaxTightTrans, LaxTightTrans.eqToHom_toPrelaxTightTrans,
    Functor.id_map]
  symm
  refine PrelaxTightTrans.eqToHom_comp_comp_eqToHom
    (congrArg LaxDoubleFunctor.toPrelaxDoubleFunctor F.toLaxMonoidalFunctor_toLaxDoubleFunctor)
    (congrArg LaxDoubleFunctor.toPrelaxDoubleFunctor
      G.toLaxMonoidalFunctor_toLaxDoubleFunctor.symm) ?_ ?_
  · intro a
    exact heq_of_eq (Subsingleton.elim _ _)
  · intro a b m
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    exact HEq.rfl

/-- An isomorphism of categories identifies lax monoidal functors and monoidal transformations
with lax double functors and tight transformations of their monoidal double categories. -/
def laxFunctorIso : IsoCat (LaxMonoidalFunctor C E)
    (LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) where
  functor := laxFunctor
  inverse := laxFunctorInverse
  unit_eq := laxFunctor_comp_inverse.symm
  counit_eq := laxFunctorInverse_comp

@[simp]
theorem laxFunctorIso_functor :
    (laxFunctorIso : IsoCat (LaxMonoidalFunctor C E)
      (LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))).functor = laxFunctor :=
  (rfl)

@[simp]
theorem laxFunctorIso_inverse :
    (laxFunctorIso : IsoCat (LaxMonoidalFunctor C E)
      (LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))).inverse =
      laxFunctorInverse := (rfl)

end TauCeti.MonoidalDouble
