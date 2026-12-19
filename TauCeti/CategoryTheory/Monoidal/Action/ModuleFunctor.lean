/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Scalar-linear module functors

The objects of `Fun_C(M,N)` retain a scalar-linear functor and its chosen coherent module
lineators. Its morphisms are equivariant natural transformations. Identity and composition
use the existing left-linear functor API. These are prerequisites for the precomposition
construction in TensorMoritaAndCentres section 2.2; neither the dual tensor category nor its
precomposition action is asserted here.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/
public section
noncomputable section
namespace CategoryTheory
open MonoidalCategory MonoidalLeftAction
variable (R : Type*) [Semiring R] (C : Type*) [Category* C] [MonoidalCategory C]
  (M : Type*) [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  (N : Type*) [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
/-- A scalar-linear functor with chosen coherent module lineators. -/
structure ModuleFunctor where
  /-- The underlying functor. -/
  toFunctor : M ⥤ N
  /-- The functor preserves sums of morphisms. -/
  isAdditive : toFunctor.Additive
  /-- The functor preserves scalar multiplication. -/
  isLinear : toFunctor.Linear R
  /-- The chosen module lineators and their unit and associativity coherence. -/
  leftLinear : toFunctor.LeftLinear C

attribute [instance] ModuleFunctor.isAdditive ModuleFunctor.isLinear ModuleFunctor.leftLinear

variable {R C M N}

namespace ModuleFunctor

/-- Equivariant natural transformations are the morphisms between module functors. -/
instance category : Category (ModuleFunctor R C M N) where
  Hom F G := {τ : F.toFunctor ⟶ G.toFunctor // NatTrans.IsLeftLinear τ C}
  id F := ⟨𝟙 F.toFunctor, inferInstance⟩
  comp τ σ := by
    letI := τ.property
    letI := σ.property
    exact ⟨τ.val ≫ σ.val, inferInstance⟩
  id_comp τ := Subtype.ext (Category.id_comp τ.val)
  comp_id τ := Subtype.ext (Category.comp_id τ.val)
  assoc τ σ υ := Subtype.ext (Category.assoc τ.val σ.val υ.val)


/-- The underlying transformation of a composite is vertical composition. -/
@[simp] theorem comp_val {F G H : ModuleFunctor R C M N} (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ ≫ σ).val = τ.val ≫ σ.val := (rfl)

/-- The identity module functor has the native identity lineators. -/
def id : ModuleFunctor R C M M where
  toFunctor := 𝟭 M
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := inferInstance

variable {P : Type*} [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]
  {L : Type*} [Category* L] [Preadditive L] [Linear R L] [MonoidalLeftAction C L]

/-- Compose module functors using the native composite left-linear structure. -/
@[expose] def comp (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P) :
    ModuleFunctor R C M P where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear :=
    { toLaxLeftLinear := Functor.LaxLeftLinear.comp (C := C) F.toFunctor G.toFunctor
      toOplaxLeftLinear := Functor.OplaxLeftLinear.comp (C := C) F.toFunctor G.toFunctor
      μₗ_comp_δₗ c x := by
        let := Functor.LeftLinear.comp (C := C) F.toFunctor G.toFunctor
        exact Functor.LeftLinear.μₗ_comp_δₗ (F.toFunctor ⋙ G.toFunctor) c x
      δₗ_comp_μₗ c x := by
        let := Functor.LeftLinear.comp (C := C) F.toFunctor G.toFunctor
        exact Functor.LeftLinear.δₗ_comp_μₗ (F.toFunctor ⋙ G.toFunctor) c x }


/-- The lax lineator of a composite is the composite of the actual module lineators. -/
@[simp]
theorem comp_lineator (F : ModuleFunctor R C M N) (G : ModuleFunctor R C N P)
    (c : C) (x : M) :
    Functor.LaxLeftLinear.μₗ (comp F G).toFunctor c x =
      Functor.LaxLeftLinear.μₗ G.toFunctor c (F.toFunctor.obj x) ≫
        G.toFunctor.map (Functor.LaxLeftLinear.μₗ F.toFunctor c x) := (rfl)


/-- Forget a module functor and an equivariant transformation to their underlying data. -/
def forget : ModuleFunctor R C M N ⥤ (M ⥤ N) where
  obj F := F.toFunctor
  map τ := τ.val
  map_id _ := (rfl)
  map_comp _ _ := (rfl)

/-- Equivariant transformations are determined by their underlying natural transformation. -/
instance forget_faithful : (forget (R := R) (C := C) (M := M) (N := N)).Faithful where
  map_injective := fun h => Subtype.ext h

/-- Precompose module functors and equivariant transformations by an actual module functor. -/
@[expose] def precompose (F : ModuleFunctor R C L M) :
    ModuleFunctor R C M N ⥤ ModuleFunctor R C L N where
  obj G := comp F G
  map τ := by
    letI := τ.property
    exact ⟨Functor.whiskerLeft F.toFunctor τ.val, by
      exact NatTrans.IsLeftLinear.whiskerLeft (C := C) (F₁ := F.toFunctor) τ.val⟩
  map_id G := by
    apply Subtype.ext
    ext x
    rfl
  map_comp τ σ := by
    apply Subtype.ext
    ext x
    rfl



/-- Precomposition uses the underlying composite functor. -/
@[simp] theorem precompose_obj_toFunctor (F : ModuleFunctor R C L M)
    (G : ModuleFunctor R C M N) :
    ((precompose F).obj G).toFunctor = F.toFunctor ⋙ G.toFunctor := (rfl)

/-- Precomposition sends every equivariant transformation to left whiskering. -/
@[simp] theorem precompose_map_val (F : ModuleFunctor R C L M)
    {G H : ModuleFunctor R C M N} (τ : G ⟶ H) :
    ((precompose F).map τ).val = Functor.whiskerLeft F.toFunctor τ.val := (rfl)

end ModuleFunctor
end CategoryTheory
