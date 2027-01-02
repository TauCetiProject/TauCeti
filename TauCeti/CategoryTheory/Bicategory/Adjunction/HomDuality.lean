/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Duality between the hom-categories of adjoints

Fix a bicategory, two objects and a predicate on the right adjoints. The category of
adjunctions whose right adjoints satisfy the predicate projects equivalently onto the
corresponding full subcategory of left adjoints and onto the opposite full subcategory
of right adjoints. A morphism between adjunctions is a pair of mates, so the projections
lose no information about 2-morphisms.

For quasicategories the predicate of interest is accessibility. This gives the
hom-category form of taking adjoints, independently of an adjoint functor theorem.
-/

public section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Bicategory.Adj

variable {B : Type u} [Bicategory.{w, v} B] {a b : Adj B}
  (P : ObjectProperty (b.obj ⟶ a.obj))

/-- Adjunctions with a prescribed property of the right adjoint. -/
abbrev withRightProperty : ObjectProperty (a ⟶ b) := fun A ↦ P A.r

/-- Left adjoints admitting a right adjoint with the prescribed property. -/
abbrev leftClass : ObjectProperty (a.obj ⟶ b.obj) :=
  fun l ↦ ∃ r, P r ∧ Nonempty (Adjunction l r)

/-- Right adjoints satisfying the prescribed property. -/
abbrev rightClass : ObjectProperty (b.obj ⟶ a.obj) :=
  fun r ↦ P r ∧ IsRightAdjoint r

/-- Forget the right adjoint and the adjunction data. -/
@[expose, simps]
def projectLeft : (withRightProperty P).FullSubcategory ⥤ (leftClass P).FullSubcategory where
  obj A := ⟨A.obj.l, A.obj.r, A.property, ⟨A.obj.adj⟩⟩
  map α := ObjectProperty.homMk α.hom.τl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the left adjoint and the adjunction data, reversing 2-morphisms. -/
@[expose, simps]
def projectRight :
    (withRightProperty P).FullSubcategory ⥤ (rightClass P).FullSubcategoryᵒᵖ where
  obj A := op ⟨A.obj.r, A.property, IsRightAdjoint.mk A.obj.adj⟩
  map α := (ObjectProperty.homMk α.hom.τr).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The missing right component is the mate of the left component. -/
def fullyFaithfulProjectLeft : (projectLeft P).FullyFaithful where
  preimage {A B} f := ObjectProperty.homMk
    ⟨f.hom, conjugateEquiv B.obj.adj A.obj.adj f.hom, rfl⟩
  map_preimage _ := rfl
  preimage_map _ := ObjectProperty.hom_ext _ (hom₂_ext rfl)

/-- The missing left component is the inverse mate of the right component. -/
def fullyFaithfulProjectRight : (projectRight P).FullyFaithful where
  preimage {A B} f := ObjectProperty.homMk
    ⟨(conjugateEquiv B.obj.adj A.obj.adj).symm f.unop.hom, f.unop.hom,
      Equiv.apply_symm_apply _ _⟩
  map_preimage _ := rfl
  preimage_map f := ObjectProperty.hom_ext _ (hom₂_ext f.hom.conjugateEquiv_symm_τr)

theorem surjective_projectLeft : Function.Surjective (projectLeft P).obj := by
  rintro ⟨l, r, hr, ⟨adj⟩⟩
  exact ⟨⟨Hom.mk adj, hr⟩, rfl⟩

theorem surjective_projectRight : Function.Surjective (projectRight P).obj := by
  rintro ⟨r, hr, h⟩
  exact ⟨⟨Hom.mk (Adjunction.ofIsRightAdjoint r), hr⟩, rfl⟩

instance : (projectLeft P).IsEquivalence where
  faithful := (fullyFaithfulProjectLeft P).faithful
  full := (fullyFaithfulProjectLeft P).full
  essSurj := Functor.essSurj_of_surj (surjective_projectLeft P)

instance : (projectRight P).IsEquivalence where
  faithful := (fullyFaithfulProjectRight P).faithful
  full := (fullyFaithfulProjectRight P).full
  essSurj := Functor.essSurj_of_surj (surjective_projectRight P)

/-- Taking right adjoints gives a contravariant equivalence of hom-categories. -/
noncomputable def homDuality :
    (leftClass P).FullSubcategory ≌ (rightClass P).FullSubcategoryᵒᵖ :=
  (projectLeft P).asEquivalence.symm.trans (projectRight P).asEquivalence

/-- On a category of chosen adjunctions, taking right adjoints agrees naturally
with the right projection, including on all pairs of mates. -/
noncomputable def projectLeftCompHomDuality :
    projectLeft P ⋙ (homDuality P).functor ≅ projectRight P :=
  Functor.isoWhiskerRight (projectLeft P).asEquivalence.unitIso.symm (projectRight P)

/-- Evaluating the duality on a left adjoint recovers any specified right adjoint
up to isomorphism. -/
noncomputable def homDualityObjIso {l : a.obj ⟶ b.obj} {r : b.obj ⟶ a.obj}
    (adj : Adjunction l r) (hr : P r) :
    (homDuality P).functor.obj ⟨l, r, hr, ⟨adj⟩⟩ ≅
      op (⟨r, hr, IsRightAdjoint.mk adj⟩ : (rightClass P).FullSubcategory) :=
  (projectLeftCompHomDuality P).app ⟨Hom.mk adj, hr⟩

end CategoryTheory.Bicategory.Adj
