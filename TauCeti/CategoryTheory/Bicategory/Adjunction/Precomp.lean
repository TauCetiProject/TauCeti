/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Precomposition adjunctions and equivalences on hom-categories

Precomposition with a right adjoint is left adjoint to precomposition with its
left adjoint. The hom-set equivalence is the inverse of Mathlib's
`Bicategory.Adjunction.homEquiv₁`. Its unit inserts the original unit before a
1-cell, and its counit removes the original counit before a 1-cell.

Precomposition with the 1-cell of an equivalence `e : a ≌ b` is an equivalence of categories
`(b ⟶ c) ≌ (a ⟶ c)`, with inverse precomposition with `e.inv`
(`Bicategory.Equivalence.precompEquivalence`). So precomposition with `e.hom ≫ s` preserves the
limits which precomposition with `s` preserves (`Bicategory.Equivalence.preservesLimit_precomp`).
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f : a ⟶ b} {g : b ⟶ a}

/-- Precomposition reverses the order of an adjoint pair on each hom-category. -/
def precomp (adj : f ⊣ g) (c : B) :
    CategoryTheory.Adjunction (Bicategory.precomp c g) (Bicategory.precomp c f) :=
  CategoryTheory.Adjunction.mkOfHomEquiv {
    homEquiv _ _ := adj.homEquiv₁.symm
    homEquiv_naturality_left_symm α β := by
      -- The transpose is indexed by composites, while precomp uses functor object maps.
      -- Normalize both object and cell maps to their defining whiskerings before rewriting.
      dsimp only [Bicategory.precomp] at β
      change adj.homEquiv₁ (α ≫ β) = g ◁ α ≫ adj.homEquiv₁ β
      simp only [homEquiv₁_apply, whiskerLeft_comp, Category.assoc]
    homEquiv_naturality_right α β := by
      -- As above, normalize precomp's object and cell maps to composites and whiskerings.
      dsimp only [Bicategory.precomp] at α
      change adj.homEquiv₁.symm (α ≫ β) = adj.homEquiv₁.symm α ≫ f ◁ β
      simp only [homEquiv₁_symm_apply, whiskerLeft_comp, Category.assoc] }

/-- The hom-category transpose is the inverse bicategorical transpose. -/
@[simp]
theorem precomp_homEquiv (adj : f ⊣ g) (c : B) (p : a ⟶ c) (q : b ⟶ c) :
    (adj.precomp c).homEquiv p q = adj.homEquiv₁.symm :=
  congrFun (congrFun (CategoryTheory.Adjunction.mkOfHomEquiv_homEquiv _) p) q

/-- The unit inserts the bicategorical unit before the input arrow. -/
@[simp]
theorem precomp_unit_app (adj : f ⊣ g) (c : B) (p : a ⟶ c) :
    (adj.precomp c).unit.app p =
      (λ_ p).inv ≫ adj.unit ▷ p ≫ (α_ f g p).hom := by
  rw [← CategoryTheory.Adjunction.homEquiv_id, precomp_homEquiv]
  -- The identity at precomp's object is the identity at the composite g ≫ p.
  change adj.homEquiv₁.symm (𝟙 (g ≫ p)) = _
  simp only [homEquiv₁_symm_apply, whiskerLeft_id, Category.comp_id]

/-- The counit removes the bicategorical counit before the input arrow. -/
@[simp]
theorem precomp_counit_app (adj : f ⊣ g) (c : B) (q : b ⟶ c) :
    (adj.precomp c).counit.app q =
      (α_ g f q).inv ≫ adj.counit ▷ q ≫ (λ_ q).hom := by
  rw [← CategoryTheory.Adjunction.homEquiv_symm_id, precomp_homEquiv]
  -- The identity at precomp's object is the identity at the composite f ≫ q.
  change adj.homEquiv₁ (𝟙 (f ≫ q)) = _
  simp only [homEquiv₁_apply, whiskerLeft_id, Category.id_comp]

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Precomposition with an equivalence `e : a ≌ b` of a bicategory, as an equivalence of categories
`(b ⟶ c) ≌ (a ⟶ c)`. -/
@[expose, simps! functor inverse]
def precompEquivalence (e : Bicategory.Equivalence a b) (c : B) : (b ⟶ c) ≌ (a ⟶ c) :=
  CategoryTheory.Equivalence.mk (precomp c e.hom) (precomp c e.inv)
    ((leftUnitorNatIso b c).symm ≪≫ (precomposing b b c).mapIso e.counit.symm ≪≫
      associatorNatIsoRight e.inv e.hom c)
    ((associatorNatIsoRight e.hom e.inv c).symm ≪≫ (precomposing a a c).mapIso e.unit.symm ≪≫
      leftUnitorNatIso a c)

/-- Precomposition with the 1-cell of an equivalence of a bicategory is an equivalence of
categories. -/
theorem isEquivalence_precomp (e : Bicategory.Equivalence a b) (c : B) :
    (precomp c e.hom).IsEquivalence :=
  (e.precompEquivalence c).isEquivalence_functor

/-- If a 1-cell `t` is isomorphic to the composite `e.hom ≫ s` of an equivalence `e` and a 1-cell
`s`, then precomposition with `t` preserves the limits which precomposition with `s` preserves. -/
theorem preservesLimit_precomp (e : Bicategory.Equivalence a b) {c d : B} {s : b ⟶ c} {t : a ⟶ c}
    (i : e.hom ≫ s ≅ t) {J : Type*} [Category* J] (K : J ⥤ (c ⟶ d))
    [Limits.PreservesLimit K (precomp d s)] : Limits.PreservesLimit K (precomp d t) :=
  have := e.isEquivalence_precomp d
  let φ : precomp d s ⋙ precomp d e.hom ≅ precomp d t :=
    (associatorNatIsoRight e.hom s d).symm ≪≫ (precomposing a c d).mapIso i
  Limits.preservesLimit_of_natIso K φ

end CategoryTheory.Bicategory.Equivalence
