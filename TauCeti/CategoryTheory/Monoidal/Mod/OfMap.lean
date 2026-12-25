/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-!
# Action axioms after a monoidal functor

Let `F : C ⥤ D` be a monoidal functor, `M` a monoid object of `C`, `X : C`, and let
`smul : M ⊗ X ⟶ X` be a candidate action morphism, not assumed to satisfy any axioms. This file
compares such a candidate with actions of the image monoid `F.obj M` on `F.obj X`, in both
directions, as `CategoryTheory.Functor.map_one_mul` and `CategoryTheory.Functor.monObjObjOfMap` do
for monoid objects.

* If the image of `smul` is the action morphism of an action of `F.obj M` on `F.obj X`, then each
  action axiom holds for `smul` after applying `F` (`CategoryTheory.Functor.map_one_smul`,
  `CategoryTheory.Functor.map_mul_smul`).
* Conversely, if each action axiom holds for `smul` after applying `F`, the image of `smul` is an
  action of `F.obj M` on `F.obj X` (`CategoryTheory.Functor.modObjObjOfMap`). When the axioms
  already hold on `X` this is `CategoryTheory.Functor.modObjObj`.
* Equivariance along a monoid morphism `φ : M ⟶ N`, the equation
  `(φ ⊗ f) ≫ γ = γ ≫ f` for a morphism `f` between objects with an action of `M` and of `N`, is
  preserved by lax monoidal functors (`CategoryTheory.Functor.tensorHom_map_comp_smul`). A monoidal
  natural transformation `τ : F ⟶ G` is equivariant along `τ.app M` between actions whose action
  morphisms are the images of one morphism `M ⊗ X ⟶ X`
  (`CategoryTheory.NatTrans.tensorHom_app_comp_smul`). Equivariance composes
  (`CategoryTheory.ModObj.tensorHom_comp_comp_smul`).

Together these move actions along base change functors which are not faithful, such as those from a
member of a cofiltered system of schemes to its limit: an action over the limit is spread out to a
member by lifting its action morphism and then the equalities expressing its axioms.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory MonObj OplaxMonoidal LaxMonoidal
open scoped Obj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D)

section Monoidal

variable [F.Monoidal] {M X : C} [MonObj M] [ModObj (F.obj M) (F.obj X)] {smul : M ⊗ X ⟶ X}

/-- If `smul` lifts the action morphism of an action of `F.obj M` on `F.obj X`, then the unit
axiom holds for it after applying `F`. -/
theorem map_one_smul (h_smul : F.map smul = δ F M X ≫ γ[F.obj M,F.obj X]) :
    F.map (η[M] ▷ X ≫ smul) = F.map (λ_ X).hom := by
  have h_one : F.map η[M] = OplaxMonoidal.η F ≫ η[F.obj M] := by
    rw [obj.η_def, Monoidal.η_ε_assoc]
  simp only [F.map_comp, h_smul, ← δ_natural_left_assoc]
  rw [h_one, comp_whiskerRight_assoc, ModObj.one_smul_self, Monoidal.map_leftUnitor]

/-- If `smul` lifts the action morphism of an action of `F.obj M` on `F.obj X`, then the
associativity axiom holds for it after applying `F`. -/
theorem map_mul_smul (h_smul : F.map smul = δ F M X ≫ γ[F.obj M,F.obj X]) :
    F.map (μ[M] ▷ X ≫ smul) = F.map ((α_ M M X).hom ≫ M ◁ smul ≫ smul) := by
  have h_mul : F.map μ[M] = δ F M M ≫ μ[F.obj M] := by
    rw [obj.μ_def, Monoidal.δ_μ_assoc]
  simp only [F.map_comp, h_smul, ← δ_natural_left_assoc, ← δ_natural_right_assoc]
  rw [h_mul, comp_whiskerRight_assoc, ModObj.mul_smul_self, Monoidal.map_associator_assoc]
  simp

end Monoidal

section LaxMonoidal

variable [F.LaxMonoidal] {M X : C} [MonObj M] (smul : M ⊗ X ⟶ X)

/-- The action of `F.obj M` on `F.obj X` given by the image `μ ≫ F.map smul` of a candidate action
morphism `smul` which satisfies the action axioms after applying `F`. -/
@[simps]
abbrev modObjObjOfMap (h_one_smul : F.map (η[M] ▷ X ≫ smul) = F.map (λ_ X).hom)
    (h_mul_smul : F.map (μ[M] ▷ X ≫ smul) = F.map ((α_ M M X).hom ≫ M ◁ smul ≫ smul)) :
    ModObj (F.obj M) (F.obj X) where
  smul := LaxMonoidal.μ F M X ≫ F.map smul
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso, obj.η_def,
      comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, h_one_smul,
      LaxMonoidal.left_unitality]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, selfLeftAction_actionObj, obj.μ_def, comp_whiskerRight,
      Category.assoc, μ_natural_left_assoc, MonoidalCategory.whiskerLeft_comp,
      μ_natural_right_assoc]
    rw [← F.map_comp, h_mul_smul]
    simp

end LaxMonoidal

section Equivariant

variable [F.LaxMonoidal] {M N X Y : C} [MonObj M] [MonObj N] [ModObj M X] [ModObj N Y]

/-- A lax monoidal functor preserves equivariance along a morphism of monoid objects: if
`(φ ⊗ f) ≫ γ = γ ≫ f`, then the same holds for `F.map φ` and `F.map f` and the transported
actions. -/
theorem tensorHom_map_comp_smul {φ : M ⟶ N} {f : X ⟶ Y}
    (h : (φ ⊗ₘ f) ≫ γ[N,Y] = γ[M,X] ≫ f) :
    letI := F.modObjObj M X
    letI := F.modObjObj N Y
    (F.map φ ⊗ₘ F.map f) ≫ γ[F.obj N,F.obj Y] = γ[F.obj M,F.obj X] ≫ F.map f := by
  have h' := congrArg F.map h
  simp only [F.map_comp] at h'
  simp only [modObjObj_smul, Category.assoc, μ_natural_assoc, h']

end Equivariant

end CategoryTheory.Functor

namespace CategoryTheory.ModObj

open MonoidalCategory MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] {M₁ M₂ M₃ X₁ X₂ X₃ : C} [MonObj M₁]
  [MonObj M₂] [MonObj M₃] [ModObj M₁ X₁] [ModObj M₂ X₂] [ModObj M₃ X₃]

/-- Equivariance along morphisms of monoid objects composes: if `f₁` is equivariant along `φ₁`
and `f₂` along `φ₂`, then `f₁ ≫ f₂` is equivariant along `φ₁ ≫ φ₂`. -/
theorem tensorHom_comp_comp_smul {φ₁ : M₁ ⟶ M₂} {φ₂ : M₂ ⟶ M₃} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    (h₁ : (φ₁ ⊗ₘ f₁) ≫ γ[M₂,X₂] = γ[M₁,X₁] ≫ f₁) (h₂ : (φ₂ ⊗ₘ f₂) ≫ γ[M₃,X₃] = γ[M₂,X₂] ≫ f₂) :
    ((φ₁ ≫ φ₂) ⊗ₘ (f₁ ≫ f₂)) ≫ γ[M₃,X₃] = γ[M₁,X₁] ≫ f₁ ≫ f₂ := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, h₂, reassoc_of% h₁]

end CategoryTheory.ModObj

namespace CategoryTheory.NatTrans

open MonoidalCategory MonObj Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (τ : F ⟶ G) [τ.IsMonoidal] {M X : C}
  [hFM : MonObj (F.obj M)] [hGM : MonObj (G.obj M)] [hFX : ModObj (F.obj M) (F.obj X)]
  [hGX : ModObj (G.obj M) (G.obj X)] {smul : M ⊗ X ⟶ X}

/-- A monoidal natural transformation `τ : F ⟶ G` is equivariant along `τ.app M` between actions
of `F.obj M` on `F.obj X` and of `G.obj M` on `G.obj X` whose action morphisms are the images of the
same morphism `smul : M ⊗ X ⟶ X`. -/
theorem tensorHom_app_comp_smul (hF : γ[F.obj M,F.obj X] = «μ» F M X ≫ F.map smul)
    (hG : γ[G.obj M,G.obj X] = «μ» G M X ≫ G.map smul) :
    (τ.app M ⊗ₘ τ.app X) ≫ γ[G.obj M,G.obj X] = γ[F.obj M,F.obj X] ≫ τ.app X := by
  rw [hF, hG, ← IsMonoidal.tensor_assoc, Category.assoc, τ.naturality]

end CategoryTheory.NatTrans
