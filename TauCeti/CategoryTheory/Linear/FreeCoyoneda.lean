/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Free modules on covariant representables

For a category whose objects may be large, the free module on the covariant representable
at an object represents evaluation there. It is projective in the diagram category.
These are the terms of the Čech resolution for a weakly initial object.
-/

public noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (R : Type v) [CommRing R]

/-- The covariant representables followed by the free module functor. -/
abbrev freeCoyoneda (C : Type u) [Category.{v} C] : Cᵒᵖ ⥤ C ⥤ ModuleCat.{v} R :=
  coyoneda ⋙ (Functor.whiskeringRight C (Type v) (ModuleCat R)).obj (ModuleCat.free R)

namespace freeCoyoneda

variable {R} {X Y Z : C} {F G : C ⥤ ModuleCat.{v} R}

theorem map_freeMk (g : Y ⟶ Z) (f : X ⟶ Y) :
    ((freeCoyoneda R C).obj (op X)).map g (ModuleCat.freeMk f) = ModuleCat.freeMk (f ≫ g) :=
  ModuleCat.free_map_apply _ _

theorem map_app_freeMk (g : X ⟶ Y) (f : Y ⟶ Z) :
    ((freeCoyoneda R C).map g.op).app Z (ModuleCat.freeMk f) = ModuleCat.freeMk (g ≫ f) :=
  ModuleCat.free_map_apply _ _

/-- Evaluate a transformation on the identity basis element. -/
@[expose] def homEquiv (X : C) (F : C ⥤ ModuleCat.{v} R) :
    ((freeCoyoneda R C).obj (op X) ⟶ F) ≃ₗ[R] F.obj X where
  toFun φ := φ.app X (ModuleCat.freeMk (𝟙 X))
  invFun x :=
    { app Y := ModuleCat.freeDesc (TypeCat.ofHom fun f : X ⟶ Y ↦ F.map f x)
      naturality Y Z g := by
        apply ModuleCat.free_hom_ext
        intro f
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, map_freeMk,
          ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.map_comp f g)) x }
  left_inv φ := by
    apply NatTrans.ext
    funext Y
    apply ModuleCat.free_hom_ext
    intro f
    have h := ConcreteCategory.congr_hom (φ.naturality f) (ModuleCat.freeMk (𝟙 X))
    rw [ConcreteCategory.comp_apply, map_freeMk, Category.id_comp,
      ConcreteCategory.comp_apply] at h
    exact (ModuleCat.freeDesc_apply _ f).trans h.symm
  right_inv x := by
    exact (ModuleCat.freeDesc_apply _ (𝟙 X)).trans
      (ConcreteCategory.congr_hom (F.map_id X) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem homEquiv_apply (φ : (freeCoyoneda R C).obj (op X) ⟶ F) :
    homEquiv X F φ = φ.app X (ModuleCat.freeMk (𝟙 X)) := rfl

theorem homEquiv_comp (φ : (freeCoyoneda R C).obj (op X) ⟶ F) (ψ : F ⟶ G) :
    homEquiv X G (φ ≫ ψ) = ψ.app X (homEquiv X F φ) := rfl

theorem homEquiv_map_comp (g : X ⟶ Y) (φ : (freeCoyoneda R C).obj (op X) ⟶ F) :
    homEquiv Y F ((freeCoyoneda R C).map g.op ≫ φ) = F.map g (homEquiv X F φ) := by
  have h := ConcreteCategory.congr_hom (φ.naturality g) (ModuleCat.freeMk (𝟙 X))
  rw [ConcreteCategory.comp_apply, map_freeMk, Category.id_comp,
    ConcreteCategory.comp_apply] at h
  rw [homEquiv_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, map_app_freeMk,
    Category.comp_id, h, homEquiv_apply]

instance projective (X : C) : Projective ((freeCoyoneda R C).obj (op X)) where
  factors {E F} φ e he := by
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (e.app X)).mp inferInstance (homEquiv X F φ)
    refine ⟨(homEquiv X E).symm x, (homEquiv X F).injective ?_⟩
    rw [homEquiv_comp, LinearEquiv.apply_symm_apply, hx]

end freeCoyoneda

end CategoryTheory
