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
  **20** (2008), no. 18, 650–738; [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2),
  Definitions 6.1 and 6.15 and Remark 6.18 (arXiv numbering).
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

/-- An identity tight transformation into a monoidal double has identity loose components. -/
@[simp]
theorem id_appLoose_monoidalDouble
    {D : Type*} [Category D] [PseudoDoubleCategory D]
    (F : LaxDoubleFunctor D (MonoidalDouble.{u₂} E)) {a b : D} (m : Loose a b) :
    (𝟙 F : F ⟶ F).appLoose m = 𝟙 (F.mapLoose m : E) :=
  PrelaxTightTrans.id_appLoose F.toPrelaxDoubleFunctor m

/-- Composition of tight transformations into a monoidal double is componentwise composition. -/
@[simp]
theorem comp_appLoose_monoidalDouble
    {D : Type*} [Category D] [PseudoDoubleCategory D]
    {F G H : LaxDoubleFunctor D (MonoidalDouble.{u₂} E)}
    (τ : F ⟶ G) (σ : G ⟶ H) {a b : D} (m : Loose a b) :
    (τ ≫ σ).appLoose m = (τ.appLoose m : (F.mapLoose m : E) ⟶ G.mapLoose m) ≫ σ.appLoose m :=
  PrelaxTightTrans.comp_appLoose τ.toPrelaxTightTrans σ.toPrelaxTightTrans m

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
def laxMonoidalToDoubleFunctor : LaxMonoidalFunctor C E ⥤
    LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) where
  obj := LaxMonoidalFunctor.toLaxDoubleFunctor
  map := LaxMonoidalFunctor.Hom.toLaxTightTrans
  map_id F := by
    refine LaxTightTrans.ext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro a b m
    simp only [cast_cell]
    simp only [LaxMonoidalFunctor.Hom.toLaxTightTrans_appLoose,
      LaxMonoidalFunctor.id_hom, NatTrans.id_app,
      LaxTightTrans.id_appLoose_monoidalDouble]
    rfl
  map_comp τ σ := by
    refine LaxTightTrans.ext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro a b m
    simp only [cast_cell]
    simp only [LaxMonoidalFunctor.Hom.toLaxTightTrans_appLoose,
      LaxMonoidalFunctor.comp_hom, NatTrans.comp_app,
      LaxTightTrans.comp_appLoose_monoidalDouble]
    rfl

/-- Evaluation at the unique tight object, on functors and transformations. -/
-- Exposed so morphism types compute to the recovered bundled monoidal functors.
@[expose]
def laxDoubleToMonoidalFunctor :
    LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) ⥤
      LaxMonoidalFunctor C E where
  obj := LaxDoubleFunctor.toLaxMonoidalFunctor
  map := LaxTightTrans.toMonoidalHom
  map_id F := by
    apply LaxMonoidalFunctor.hom_ext
    apply NatTrans.ext
    funext m
    simp only [LaxTightTrans.toMonoidalHom_app, LaxMonoidalFunctor.id_hom, NatTrans.id_app,
      LaxTightTrans.id_appLoose_monoidalDouble]
    rfl
  map_comp τ σ := by
    apply LaxMonoidalFunctor.hom_ext
    apply NatTrans.ext
    funext m
    simp only [LaxTightTrans.toMonoidalHom_app, LaxMonoidalFunctor.comp_hom, NatTrans.comp_app,
      LaxTightTrans.comp_appLoose_monoidalDouble]
    rfl

@[simp]
theorem laxMonoidalToDoubleFunctor_obj (F : LaxMonoidalFunctor C E) :
    (laxMonoidalToDoubleFunctor : LaxMonoidalFunctor C E ⥤ LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).obj F = F.toLaxDoubleFunctor := (rfl)

@[simp]
theorem laxMonoidalToDoubleFunctor_map {F G : LaxMonoidalFunctor C E} (τ : F ⟶ G) :
    (laxMonoidalToDoubleFunctor : LaxMonoidalFunctor C E ⥤ LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).map τ = τ.toLaxTightTrans := (rfl)

@[simp]
theorem laxDoubleToMonoidalFunctor_obj
    (F : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) :
    laxDoubleToMonoidalFunctor.obj F = F.toLaxMonoidalFunctor := (rfl)

@[simp]
theorem laxDoubleToMonoidalFunctor_map
    {F G : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)} (τ : F ⟶ G) :
    laxDoubleToMonoidalFunctor.map τ = τ.toMonoidalHom := (rfl)

/-- The monoidal round trip is the identity on functors and natural transformations. -/
@[simp]
theorem laxMonoidalToDoubleFunctor_comp_inverse :
    (laxMonoidalToDoubleFunctor : LaxMonoidalFunctor C E ⥤ LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) ⋙ laxDoubleToMonoidalFunctor = 𝟭 _ := by
  refine Functor.hext
    (fun F ↦ LaxMonoidalFunctor.toLaxDoubleFunctor_toLaxMonoidalFunctor F) ?_
  intro F G τ
  apply heq_of_eq
  apply LaxMonoidalFunctor.hom_ext
  apply NatTrans.ext
  funext m
  exact (LaxTightTrans.toMonoidalHom_app
    (LaxMonoidalFunctor.Hom.toLaxTightTrans.{u₁, u₂} τ) m).trans
      (LaxMonoidalFunctor.Hom.toLaxTightTrans_appLoose.{u₁, u₂} τ m)

/-- Evaluation followed by the double construction is the identity, including transformations. -/
@[simp]
theorem laxDoubleToMonoidalFunctor_comp :
    (laxDoubleToMonoidalFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) ⥤ LaxMonoidalFunctor C E) ⋙
      laxMonoidalToDoubleFunctor = 𝟭 _ := by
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
    exact heq_of_eq ((LaxMonoidalFunctor.Hom.toLaxTightTrans_appLoose.{u₁, u₂}
      τ.toMonoidalHom m).trans
      (LaxTightTrans.toMonoidalHom_app τ m)).symm

/-- An isomorphism of categories identifies lax monoidal functors and monoidal transformations
with lax double functors and tight transformations of their monoidal double categories. -/
def laxMonoidalFunctorIsoCat : IsoCat (LaxMonoidalFunctor C E)
    (LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) where
  functor := laxMonoidalToDoubleFunctor
  inverse := laxDoubleToMonoidalFunctor
  unit_eq := laxMonoidalToDoubleFunctor_comp_inverse.symm
  counit_eq := laxDoubleToMonoidalFunctor_comp

@[simp]
theorem laxMonoidalFunctorIsoCat_functor :
    (laxMonoidalFunctorIsoCat : IsoCat (LaxMonoidalFunctor C E)
      (LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))).functor =
        laxMonoidalToDoubleFunctor :=
  (rfl)

@[simp]
theorem laxMonoidalFunctorIsoCat_inverse :
    (laxMonoidalFunctorIsoCat : IsoCat (LaxMonoidalFunctor C E)
      (LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))).inverse =
      laxDoubleToMonoidalFunctor := (rfl)

/-- The forward comparison is an isomorphism of categories. -/
instance : (laxMonoidalToDoubleFunctor : LaxMonoidalFunctor C E ⥤ LaxDoubleFunctor
    (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).IsIso := by
  rw [← laxMonoidalFunctorIsoCat_functor]
  infer_instance

/-- The reverse comparison is an isomorphism of categories. -/
instance : (laxDoubleToMonoidalFunctor : LaxDoubleFunctor
    (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) ⥤ LaxMonoidalFunctor C E).IsIso := by
  rw [← laxMonoidalFunctorIsoCat_inverse]
  infer_instance

end TauCeti.MonoidalDouble

/-! ### Compatibility with horizontal composition -/

-- These equations use explicit rewriting: the intermediate tight universe occurs only on the RHS.

universe u₃ v₃ w₃

variable {K : Type w₃} [Category.{v₃} K] [MonoidalCategory K]

namespace CategoryTheory.LaxMonoidalFunctor.Hom

/-- Left whiskering of a monoidal transformation corresponds to left whiskering of tight
transformations, transported along preservation of composition. -/
theorem toLaxTightTrans_whiskerLeft {F : LaxMonoidalFunctor C E}
    {G H : LaxMonoidalFunctor E K} (τ : G ⟶ H) :
    (⟨Functor.whiskerLeft F.toFunctor τ.hom,
      by
        dsimp only [LaxMonoidalFunctor.of]
        have := τ.isMonoidal
        exact NatTrans.IsMonoidal.whiskerLeft (F₁ := F.toFunctor) τ.hom⟩ :
        LaxMonoidalFunctor.of (F.toFunctor ⋙ G.toFunctor) ⟶
          LaxMonoidalFunctor.of (F.toFunctor ⋙ H.toFunctor)).toLaxTightTrans =
      eqToHom (LaxMonoidalFunctor.toLaxDoubleFunctor_comp F G) ≫
        LaxTightTrans.whiskerLeft
          (F.toLaxDoubleFunctor : LaxDoubleFunctor
            (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))
          (τ.toLaxTightTrans : LaxTightTrans
            (G.toLaxDoubleFunctor : LaxDoubleFunctor
              (MonoidalDouble.{u₂} E) (MonoidalDouble.{u₃} K)) H.toLaxDoubleFunctor) ≫
        eqToHom (LaxMonoidalFunctor.toLaxDoubleFunctor_comp F H).symm := by
  apply LaxTightTrans.ext_toPrelax
  simp only [LaxTightTrans.comp_toPrelaxTightTrans,
    LaxTightTrans.eqToHom_toPrelaxTightTrans]
  symm
  refine PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ ?_ ?_
  · intro a
    exact heq_of_eq (Subsingleton.elim _ _)
  · intro a b m
    rw [LaxTightTrans.whiskerLeft_toPrelaxTightTrans,
      PrelaxTightTrans.whiskerLeft_appLoose]
    apply heq_of_eq
    simp only [toLaxTightTrans_appLoose]
    -- Both sides evaluate the whiskered natural transformation at m.
    rfl

/-- Right whiskering of a monoidal transformation corresponds to right whiskering of tight
transformations, transported along preservation of composition. -/
theorem toLaxTightTrans_whiskerRight {F G : LaxMonoidalFunctor C E} (τ : F ⟶ G)
    (H : LaxMonoidalFunctor E K) :
    (⟨Functor.whiskerRight τ.hom H.toFunctor,
      by
        dsimp only [LaxMonoidalFunctor.of]
        have := τ.isMonoidal
        exact NatTrans.IsMonoidal.whiskerRight (G₁ := H.toFunctor) τ.hom⟩ :
        LaxMonoidalFunctor.of (F.toFunctor ⋙ H.toFunctor) ⟶
          LaxMonoidalFunctor.of (G.toFunctor ⋙ H.toFunctor)).toLaxTightTrans =
      eqToHom (LaxMonoidalFunctor.toLaxDoubleFunctor_comp F H) ≫
        LaxTightTrans.whiskerRight
          (τ.toLaxTightTrans : LaxTightTrans
            (F.toLaxDoubleFunctor : LaxDoubleFunctor
              (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) G.toLaxDoubleFunctor)
          (H.toLaxDoubleFunctor : LaxDoubleFunctor
            (MonoidalDouble.{u₂} E) (MonoidalDouble.{u₃} K)) ≫
        eqToHom (LaxMonoidalFunctor.toLaxDoubleFunctor_comp G H).symm := by
  apply LaxTightTrans.ext_toPrelax
  simp only [LaxTightTrans.comp_toPrelaxTightTrans,
    LaxTightTrans.eqToHom_toPrelaxTightTrans]
  symm
  refine PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ ?_ ?_
  · intro a
    exact heq_of_eq (Subsingleton.elim _ _)
  · intro a b m
    rw [LaxTightTrans.whiskerRight_toPrelaxTightTrans,
      PrelaxTightTrans.whiskerRight_appLoose]
    apply heq_of_eq
    simp only [toLaxTightTrans_appLoose]
    -- Both sides apply the underlying functor of H to the component at m.
    rfl

end CategoryTheory.LaxMonoidalFunctor.Hom
