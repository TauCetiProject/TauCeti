/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SmallObject.Construction

/-!
# Functoriality of the one-step small object construction

For a family `f` of morphisms, the one-step construction of the small object argument attaches to a
morphism `π` one cell for every commutative square from a member of `f` to `π`. These squares are
the elements of `SmallObject.FunctorObjIndex f π`. This file records that they depend functorially
on `π` as an object of the arrow category (`SmallObject.FunctorObjIndex.map`), and that the
inclusion of the cells into the resulting object is natural
(`SmallObject.ρFunctorObj_naturality`).
-/

public section

universe v u uι

namespace CategoryTheory

open Limits

namespace SmallObject

variable {C : Type u} [Category.{v} C] {ι : Type uι} {A B : ι → C} (f : ∀ i, A i ⟶ B i)

namespace FunctorObjIndex

/-- Equality of square indices is determined by their generator and boundary maps. -/
lemma ext {π : Arrow C} {i : ι} {t₁ t₂ : A i ⟶ π.left} {b₁ b₂ : B i ⟶ π.right}
    {w₁ : t₁ ≫ π.hom = f i ≫ b₁} {w₂ : t₂ ≫ π.hom = f i ≫ b₂}
    (ht : t₁ = t₂) (hb : b₁ = b₂) :
    (FunctorObjIndex.mk i t₁ b₁ w₁ : FunctorObjIndex f π.hom) =
      FunctorObjIndex.mk i t₂ b₂ w₂ := by
  subst ht
  subst hb
  rfl

/-- Postcomposition of a commutative square from a generator to `π` with a morphism of arrows
`τ : π ⟶ π'`. -/
abbrev map {π π' : Arrow C} (τ : π ⟶ π') (x : FunctorObjIndex f π.hom) :
    FunctorObjIndex f π'.hom :=
  FunctorObjIndex.mk x.i (x.t ≫ τ.left) (x.b ≫ τ.right) (by simp)

@[simp]
lemma map_id {π : Arrow C} (x : FunctorObjIndex f π.hom) : map f (𝟙 π) x = x := by
  apply FunctorObjIndex.ext <;> simp

lemma map_comp {π π' π'' : Arrow C} (τ : π ⟶ π') (τ' : π' ⟶ π'')
    (x : FunctorObjIndex f π.hom) :
    map f (τ ≫ τ') x = map f τ' (map f τ x) := by
  apply FunctorObjIndex.ext <;> simp [map, Category.assoc]

end FunctorObjIndex

/-- The target-coproduct inclusion is natural in the lifting square. -/
@[reassoc (attr := simp)]
lemma ρFunctorObj_naturality {S T X Y : C} {πX : X ⟶ S} {πY : Y ⟶ T}
    [HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C]
    [HasColimitsOfShape (Discrete (FunctorObjIndex f πY)) C]
    [HasPushout (functorObjTop f πX) (functorObjLeft f πX)]
    [HasPushout (functorObjTop f πY) (functorObjLeft f πY)]
    (τ : Arrow.mk πX ⟶ Arrow.mk πY) :
    ρFunctorObj f πX ≫ functorMap f τ = functorMapTgt f τ ≫ ρFunctorObj f πY := by
  simp [functorMap, pushout.map, ρFunctorObj]

end SmallObject

end CategoryTheory
