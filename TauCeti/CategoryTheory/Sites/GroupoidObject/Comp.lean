/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GroupoidObject

/-!
# Composing families of arrows of a groupoid object

Let `G` be a groupoid object in presheaves of types, with presheaf of arrows `G.R`. A morphism
`f : A ⟶ G.R` is a family of arrows of `G` parametrized by `A`. Two families `f` and `g` with
`f ≫ G.t = g ≫ G.s` have a composite `TauCeti.CategoryTheory.GroupoidObject.comp`, which is formed
pointwise. This file defines it and gives the cancellation laws of the composition and the
inverse on sections, and the sources and targets of identities, inverses and composites as
identities of morphisms of presheaves.

## Main definitions

* `TauCeti.CategoryTheory.GroupoidObject.comp`: the composite of two families of arrows.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] (G : GroupoidObject.{w} C)

/-- An arrow `f` followed by the composite of its inverse and `g` is `g`. -/
@[simp]
lemma c_i_c {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U (G.i.app U f) = G.s.app U g)
    (h' : G.t.app U f = G.s.app U (G.c (G.i.app U f) g h)) :
    G.c f (G.c (G.i.app U f) g h) h' = g := by
  rw [← G.c_assoc _ _ _ (G.s_i f).symm h]
  exact (G.c_congr (G.c_i f) rfl _).trans (G.e_c' _ _ _)

/-- The inverse of an arrow `f` followed by the composite of `f` and `g` is `g`. -/
@[simp]
lemma i_c_c {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U f = G.s.app U g)
    (h' : G.t.app U (G.i.app U f) = G.s.app U (G.c f g h)) :
    G.c (G.i.app U f) (G.c f g h) h' = g := by
  rw [← G.c_assoc _ _ _ (G.t_i f) h]
  exact (G.c_congr (G.i_c f) rfl _).trans (G.e_c' _ _ _)

/-- The composite of `f` and the inverse of `g`, followed by `g`, is `f`. -/
@[simp]
lemma c_i_c_right {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U f = G.s.app U (G.i.app U g))
    (h' : G.t.app U (G.c f (G.i.app U g) h) = G.s.app U g) :
    G.c (G.c f (G.i.app U g) h) g h' = f := by
  rw [G.c_assoc _ _ _ h (G.t_i g)]
  exact (G.c_congr rfl (G.i_c g) _).trans (G.c_e' _ _ _)

/-- The composite of `f` and `g`, followed by the inverse of `g`, is `f`. -/
@[simp]
lemma c_c_i_right {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U f = G.s.app U g)
    (h' : G.t.app U (G.c f g h) = G.s.app U (G.i.app U g)) :
    G.c (G.c f g h) (G.i.app U g) h' = f := by
  rw [G.c_assoc _ _ _ h (G.s_i g).symm]
  exact (G.c_congr rfl (G.c_i g) _).trans (G.c_e' _ _ _)

/-- The source of the identity of an object is the object. -/
@[reassoc (attr := simp)]
lemma e_comp_s : G.e ≫ G.s = 𝟙 G.X := by
  ext U x
  exact G.s_e x

/-- The target of the identity of an object is the object. -/
@[reassoc (attr := simp)]
lemma e_comp_t : G.e ≫ G.t = 𝟙 G.X := by
  ext U x
  exact G.t_e x

/-- The source of the inverse of an arrow is its target. -/
@[reassoc (attr := simp)]
lemma i_comp_s : G.i ≫ G.s = G.t := by
  ext U a
  exact G.s_i _

/-- The target of the inverse of an arrow is its source. -/
@[reassoc (attr := simp)]
lemma i_comp_t : G.i ≫ G.t = G.s := by
  ext U a
  exact G.t_i _

/-- Taking inverses twice is the identity. -/
@[reassoc (attr := simp)]
lemma i_comp_i : G.i ≫ G.i = 𝟙 G.R := by
  ext U a
  exact G.i_i a

/-- Taking inverses is an automorphism of the presheaf of arrows. -/
instance isIso_i : IsIso G.i :=
  ⟨G.i, G.i_comp_i, G.i_comp_i⟩

section Comp

variable {A : Cᵒᵖ ⥤ Type w}

/-- The composite of two families of arrows `f` and `g` such that the target of `f` is the source of
`g`. -/
def comp (f g : A ⟶ G.R) (h : f ≫ G.t = g ≫ G.s) : A ⟶ G.R where
  app U := ↾fun a ↦ G.c (f.app U a) (g.app U a) (ConcreteCategory.congr_hom (congr_app h U) a)
  naturality U V φ := by
    ext a
    exact (G.c_congr (NatTrans.naturality_apply f φ a) (NatTrans.naturality_apply g φ a) _).trans
      (G.map_c φ _ _ _).symm

variable (f g : A ⟶ G.R) (h : f ≫ G.t = g ≫ G.s)

/-- The composite of two families of arrows is formed pointwise. -/
@[simp]
lemma comp_app_apply {U : Cᵒᵖ} (a : A.obj U) :
    (G.comp f g h).app U a =
      G.c (f.app U a) (g.app U a) (ConcreteCategory.congr_hom (congr_app h U) a) :=
  (rfl)

/-- The source of a composite is the source of the first family. -/
@[reassoc (attr := simp)]
lemma comp_s : G.comp f g h ≫ G.s = f ≫ G.s := by
  ext U a
  exact G.s_c _ _ _

/-- The target of a composite is the target of the second family. -/
@[reassoc (attr := simp)]
lemma comp_t : G.comp f g h ≫ G.t = g ≫ G.t := by
  ext U a
  exact G.t_c _ _ _

/-- Composites of families of arrows are compatible with a change of the parameters. -/
lemma precomp_comp {B : Cᵒᵖ ⥤ Type w} (k : B ⟶ A) :
    k ≫ G.comp f g h = G.comp (k ≫ f) (k ≫ g) (by simp [h]) := by
  ext U a
  simp

/-- Composition of families of arrows is associative. -/
lemma comp_assoc (k : A ⟶ G.R) (h' : g ≫ G.t = k ≫ G.s) :
    G.comp (G.comp f g h) k (by simpa using h') = G.comp f (G.comp g k h') (by simpa using h) := by
  ext U a
  exact G.c_assoc _ _ _ _ _

/-- The identities of the sources, followed by a family of arrows, are that family. -/
@[simp]
lemma e_comp : G.comp (f ≫ G.s ≫ G.e) f (by simp) = f := by
  ext U a
  exact G.e_c _

/-- A family of arrows, followed by the identities of the targets, is that family. -/
@[simp]
lemma comp_e : G.comp f (f ≫ G.t ≫ G.e) (by simp) = f := by
  ext U a
  exact G.c_e _

/-- A family of arrows, followed by its inverse, is the family of identities of the sources. -/
@[simp]
lemma comp_i : G.comp f (f ≫ G.i) (by simp) = f ≫ G.s ≫ G.e := by
  ext U a
  exact G.c_i _

/-- The inverse of a family of arrows, followed by the family, is the family of identities of the
targets. -/
@[simp]
lemma i_comp : G.comp (f ≫ G.i) f (by simp) = f ≫ G.t ≫ G.e := by
  ext U a
  exact G.i_c _

end Comp

end TauCeti.CategoryTheory.GroupoidObject
