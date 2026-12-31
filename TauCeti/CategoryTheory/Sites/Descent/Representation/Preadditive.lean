/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Pullback
import TauCeti.CategoryTheory.Functor.ReflectsIso.Additive

/-!
# Representations in a pseudofunctor with additive structure

If the categories `F(X)` of a pseudofunctor `F` are preadditive and its pullback functors are
additive, then the representations of a presheaf of groups in `F` form a preadditive category.
Forgetting the action is additive. Given a base morphism and a homomorphism from the new group
presheaf to the restriction of the original one, the pullback functor
(`CategoryTheory.Pseudofunctor.Representation.pullback`) is also additive.
When descent along a family is an equivalence, the functor associated with any cocycle on that
family is additive.

The operations on morphisms and the transfer of the additive group structure follow the pattern
of Kim Morrison's construction for a fixed monoid in `Mathlib.CategoryTheory.Action.Limits`.
Here equivariance must hold after pullback along every arrow to the base.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.Representation

universe v v' u u'

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C}
  {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}} [∀ X, Preadditive (F.obj X)]
  [∀ ⦃X Y : LocallyDiscrete Cᵒᵖ⦄ (f : X ⟶ Y), (F.map f).toFunctor.Additive]
  {V W : F.Representation G}

/-- Add representation morphisms by adding their underlying maps. -/
instance : Add (V ⟶ W) := ⟨fun φ ψ ↦ { hom := φ.hom + ψ.hom, comm _ _ _ := by simp [Hom.comm] }⟩

/-- Negate a representation morphism by negating its underlying map. -/
instance : Neg (V ⟶ W) := ⟨fun φ ↦ { hom := -φ.hom, comm _ _ _ := by simp [Hom.comm] }⟩

/-- Subtract representation morphisms by subtracting their underlying maps. -/
instance : Sub (V ⟶ W) := ⟨fun φ ψ ↦ { hom := φ.hom - ψ.hom, comm _ _ _ := by simp [Hom.comm] }⟩

/-- Natural numbers act on representation morphisms through their underlying maps. -/
instance : SMul ℕ (V ⟶ W) :=
  ⟨fun n φ ↦ { hom := n • φ.hom, comm _ _ _ := by simp [Functor.map_nsmul, Preadditive.comp_nsmul,
    Preadditive.nsmul_comp, Hom.comm] }⟩

/-- Integers act on representation morphisms through their underlying maps. -/
instance : SMul ℤ (V ⟶ W) :=
  ⟨fun n φ ↦ { hom := n • φ.hom, comm _ _ _ := by simp [Functor.map_zsmul, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Hom.comm] }⟩

/-- Taking the underlying morphism preserves the sum. -/
@[simp]
lemma add_hom (φ ψ : V ⟶ W) : (φ + ψ).hom = φ.hom + ψ.hom := (rfl)

/-- Taking the underlying morphism preserves the negative. -/
@[simp]
lemma neg_hom (φ : V ⟶ W) : (-φ).hom = -φ.hom := (rfl)

/-- Taking the underlying morphism preserves the difference. -/
@[simp]
lemma sub_hom (φ ψ : V ⟶ W) : (φ - ψ).hom = φ.hom - ψ.hom := (rfl)

/-- Taking the underlying morphism preserves the natural multiple. -/
@[simp]
lemma nsmul_hom (n : ℕ) (φ : V ⟶ W) : (n • φ).hom = n • φ.hom := (rfl)

/-- Taking the underlying morphism preserves the integer multiple. -/
@[simp]
lemma zsmul_hom (n : ℤ) (φ : V ⟶ W) : (n • φ).hom = n • φ.hom := (rfl)

/-- Representations in a pseudofunctor with preadditive values and additive pullback functors form a
preadditive category. Morphisms are added on the underlying objects. -/
instance : Preadditive (F.Representation G) where
  homGroup _ _ := Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ Hom.ext) zero_hom add_hom
    neg_hom sub_hom (fun φ n ↦ nsmul_hom n φ) (fun φ n ↦ zsmul_hom n φ)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add ..)

/-- Forgetting the action is additive. -/
instance : (forget F G).Additive where

/-- Pullback of representations along a base map and a compatible group map is additive. -/
instance {S' : C} {G' : (Over S')ᵒᵖ ⥤ GrpCat.{v'}} (p : S' ⟶ S) (φ : G' ⟶ (Over.map p).op ⋙ G) :
    (pullback (F := F) p φ).Additive where
  map_add := hom_ext <| by
    simp only [pullback_map_hom, add_hom]
    -- The underlying objects agree by definition (`pullback_obj_obj`).
    exact (F.map p.op.toLoc).toFunctor.map_add

end CategoryTheory.Pseudofunctor.Representation

namespace CategoryTheory.PresheafOfGroups.OneCocycle

open Pseudofunctor.LocallyDiscreteOpToCat

universe t v v' u u'

/-- For a pseudofunctor with preadditive fibres and additive pullbacks, a cocycle on a family
along which descent is an equivalence gives an additive functor on representations. -/
instance additive_associated {C : Type u} [Category.{v} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C} {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}}
    {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S} [∀ X, Preadditive (F.obj X)]
    [∀ ⦃X Y : LocallyDiscrete Cᵒᵖ⦄ (g : X ⟶ Y), (F.map g).toFunctor.Additive]
    [(F.toDescentData f).IsEquivalence] (γ : OneCocycle G fun i ↦ Over.mk (f i)) :
    (γ.associated (F := F)).Additive :=
  have (i : ι) : (γ.associated (F := F) ⋙ (F.map (f i).op.toLoc).toFunctor).Additive :=
    Functor.additive_of_iso (γ.associatedCompMapIso (F := F) i).symm
  ((F.faithful_toDescentData_iff f).1 inferInstance).additive_of_comp (γ.associated (F := F))

end CategoryTheory.PresheafOfGroups.OneCocycle
