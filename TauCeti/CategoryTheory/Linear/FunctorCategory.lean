/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linearity of evaluation, of `colim` and of flipped functors

For an `R`-linear category `C`, the functor category `J ⥤ C` is `R`-linear with the objectwise
scalar action (`CategoryTheory.functorCategoryLinear`). This file records four consequences, the
scalar counterparts of the additivity of evaluation, of `colim` and of `Functor.flip`:

* `CategoryTheory.Limits.biproductFunctor_linear`: a biproduct of linear functors is linear;
* `CategoryTheory.evaluation_obj_linear`: evaluation at an object is an `R`-linear functor;
* `CategoryTheory.Limits.colim_linear`: taking colimits of shape `J` is an `R`-linear functor
  `(J ⥤ C) ⥤ C`, since a map out of a colimit is determined by its composites with the
  colimit insertions;
* `CategoryTheory.Functor.flip_linear`: if `F : C ⥤ D ⥤ E` is objectwise `R`-linear, that is, each
  `F.obj X` is `R`-linear, then `F.flip : D ⥤ C ⥤ E` is `R`-linear.
-/

public section

namespace CategoryTheory

open Limits

variable (R : Type*) [Semiring R]

/-- Evaluation at an object is a linear functor on the category of functors. -/
instance evaluation_obj_linear {J C : Type*} [Category* J] [Category* C] [Preadditive C]
    [Linear R C] (j : J) : ((evaluation J C).obj j).Linear R where
  map_smul _ _ := NatTrans.app_smul _ _ _

/-- **`colim` is linear.** For an `R`-linear category `C` with colimits of shape `J`, taking the
colimit is an `R`-linear functor `(J ⥤ C) ⥤ C`. -/
instance Limits.colim_linear {J C : Type*} [Category* J] [Category* C] [Preadditive C]
    [Linear R C] [HasColimitsOfShape J C] : (colim (J := J) (C := C)).Linear R where
  map_smul {F G} α r := colimit.hom_ext fun j ↦ by
    rw [colimit.ι_map, Linear.comp_smul, colimit.ι_map, NatTrans.app_smul, Linear.smul_comp]

/-- **Flipping an objectwise linear functor gives a linear functor.** If each `F.obj X` is
`R`-linear, then `F.flip` is `R`-linear. -/
instance Functor.flip_linear {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive D] [Preadditive E] [CategoryTheory.Linear R D] [CategoryTheory.Linear R E]
    (F : C ⥤ D ⥤ E)
    [∀ X, (F.obj X).Linear R] : F.flip.Linear R where
  map_smul f r := by
    ext X
    exact Functor.map_smul (F.obj X) r f

/-- A biproduct of scalar-linear functors is scalar-linear. -/
instance Limits.biproductFunctor_linear {J C D : Type*}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    (P : J → C ⥤ D) [HasBiproduct P] [∀ j, (P j).Linear R] :
    (⨁ P).Linear R := by
  apply (Functor.linear_iff R _).2
  intro X r
  -- Scalar identities form a natural transformation even before linearity is known.
  let α : (⨁ P) ⟶ (⨁ P) :=
    { app := fun Y ↦ (⨁ P).map (r • 𝟙 Y)
      naturality := by
        intro Y Z f
        simp only [← Functor.map_comp, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id] }
  have h : α = r • 𝟙 (⨁ P) := by
    apply biproduct.hom_ext'
    intro j
    apply NatTrans.ext
    funext Y
    change (biproduct.ι P j).app Y ≫ (⨁ P).map (r • 𝟙 Y) =
      (biproduct.ι P j).app Y ≫ (r • 𝟙 ((⨁ P).obj Y))
    rw [← (biproduct.ι P j).naturality, Functor.map_smul, Functor.map_id,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  simpa only [NatTrans.app_smul, NatTrans.id_app] using
    congrArg (fun β : (⨁ P) ⟶ (⨁ P) ↦ β.app X) h

end CategoryTheory
