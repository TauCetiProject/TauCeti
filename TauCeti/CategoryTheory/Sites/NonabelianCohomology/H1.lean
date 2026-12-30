/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1

/-!
# Extensionality and images of 1-cocycles of presheaves of groups

Mathlib's `CategoryTheory.PresheafOfGroups.OneCocycle` is the structure of `1`-cocycles of a
presheaf of groups on a family of objects. This file shows that such a cocycle is determined by its
values (`CategoryTheory.PresheafOfGroups.OneCocycle.ext`) and defines its image under a homomorphism
of presheaves of groups (`CategoryTheory.PresheafOfGroups.OneCocycle.map`), functorially in the
homomorphism.
-/

public section

universe t w v u

namespace CategoryTheory.PresheafOfGroups

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} {I : Type t} {U : I → C}

/-- Two `1`-cocycles are equal if they have the same values. -/
@[ext]
lemma OneCocycle.ext {γ γ' : OneCocycle G U}
    (h : ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j), γ.ev i j a b = γ'.ev i j a b) :
    γ = γ' := by
  cases γ
  cases γ'
  congr
  ext i j T a b
  exact h i j a b

/-- The image of a `1`-cocycle under a homomorphism of presheaves of groups. -/
def OneCocycle.map {G' : Cᵒᵖ ⥤ GrpCat.{w}} (γ : OneCocycle G U) (φ : G ⟶ G') :
    OneCocycle G' U where
  ev i j T a b := φ.app (.op T) (γ.ev i j a b)
  ev_precomp _ _ _ _ _ _ _ := by rw [← NatTrans.naturality_apply, γ.ev_precomp]
  ev_trans _ _ _ _ _ _ _ := by rw [← map_mul, γ.ev_trans]

/-- The value of the image cocycle is the image of the value of the original cocycle. -/
@[simp]
lemma OneCocycle.map_ev {G' : Cᵒᵖ ⥤ GrpCat.{w}} (γ : OneCocycle G U) (φ : G ⟶ G')
    (i j : I) {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    (γ.map φ).ev i j a b = φ.app (.op T) (γ.ev i j a b) :=
  (rfl)

/-- The identity homomorphism fixes every cocycle. -/
@[simp]
lemma OneCocycle.map_id (γ : OneCocycle G U) : γ.map (𝟙 G) = γ := by
  ext i j T a b
  simp

/-- Mapping a cocycle twice agrees with mapping it along the composite homomorphism. -/
@[simp]
lemma OneCocycle.map_map {G' G'' : Cᵒᵖ ⥤ GrpCat.{w}} (γ : OneCocycle G U) (φ : G ⟶ G')
    (ψ : G' ⟶ G'') : (γ.map φ).map ψ = γ.map (φ ≫ ψ) := by
  ext i j T a b
  simp

/-- A homomorphism of presheaves of groups preserves the trivial cocycle. -/
@[simp]
protected lemma OneCocycle.map_one {G' : Cᵒᵖ ⥤ GrpCat.{w}} (φ : G ⟶ G') :
    (1 : OneCocycle G U).map φ = 1 := by
  ext i j T a b
  simp

end CategoryTheory.PresheafOfGroups
