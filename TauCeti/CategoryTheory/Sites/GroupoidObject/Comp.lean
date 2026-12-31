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
`f ≫ G.t = g ≫ G.s` have a composite `TauCeti.CategoryTheory.GroupoidObject.compArrows`, which is
formed pointwise. This file defines it and gives its source and target, its compatibility with a
change of the parameters, and the associativity, unit and inverse laws, as identities of morphisms
of presheaves.

## Main definitions

* `TauCeti.CategoryTheory.GroupoidObject.compArrows`: the composite of two families of arrows.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] (G : GroupoidObject.{w} C) {A : Cᵒᵖ ⥤ Type w}

/-- The composite of two families of arrows `f` and `g` such that the target of `f` is the source of
`g`. -/
def compArrows (f g : A ⟶ G.R) (h : f ≫ G.t = g ≫ G.s) : A ⟶ G.R where
  app U := ↾fun a ↦ G.c (f.app U a) (g.app U a) (ConcreteCategory.congr_hom (congr_app h U) a)
  naturality U V φ := by
    ext a
    exact (G.c_congr (NatTrans.naturality_apply f φ a) (NatTrans.naturality_apply g φ a) _).trans
      (G.map_c φ _ _ _).symm

variable (f g : A ⟶ G.R) (h : f ≫ G.t = g ≫ G.s)

/-- The composite of two families of arrows is formed pointwise. -/
@[simp]
lemma compArrows_app_apply {U : Cᵒᵖ} (a : A.obj U) :
    (G.compArrows f g h).app U a =
      G.c (f.app U a) (g.app U a) (ConcreteCategory.congr_hom (congr_app h U) a) :=
  (rfl)

/-- The source of a composite is the source of the first family. -/
@[reassoc (attr := simp)]
lemma compArrows_comp_s : G.compArrows f g h ≫ G.s = f ≫ G.s := by
  ext U a
  exact G.s_c _ _ _

/-- The target of a composite is the target of the second family. -/
@[reassoc (attr := simp)]
lemma compArrows_comp_t : G.compArrows f g h ≫ G.t = g ≫ G.t := by
  ext U a
  exact G.t_c _ _ _

/-- Composites of families of arrows are compatible with a change of the parameters. -/
@[reassoc (attr := simp)]
lemma comp_compArrows {B : Cᵒᵖ ⥤ Type w} (k : B ⟶ A) :
    k ≫ G.compArrows f g h = G.compArrows (k ≫ f) (k ≫ g) (by simp [h]) := by
  ext U a
  simp

/-- The inverse of a composite is the composite of the inverses in the opposite order. -/
@[reassoc (attr := simp)]
lemma compArrows_comp_i :
    G.compArrows f g h ≫ G.i = G.compArrows (g ≫ G.i) (f ≫ G.i) (by simp [h]) := by
  ext U a
  let φ : (⟨G.s.app U (f.app U a)⟩ : Fiber.{w} G U) ⟶ ⟨G.s.app U (g.app U a)⟩ :=
    ⟨f.app U a, rfl, congr($(h).app U a)⟩
  let ψ : (⟨G.s.app U (g.app U a)⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U (g.app U a)⟩ :=
    ⟨g.app U a, rfl, rfl⟩
  have h' := congrArg Fiber.Hom.arr (IsIso.inv_comp (f := φ) (h := ψ))
  rw [Fiber.inv_arr, Fiber.comp_arr, Fiber.comp_arr] at h'
  exact h'.trans (G.c_congr (Fiber.inv_arr ψ) (Fiber.inv_arr φ) _)

/-- Composition of families of arrows is associative. -/
lemma compArrows_assoc (k : A ⟶ G.R) (h' : g ≫ G.t = k ≫ G.s) :
    G.compArrows (G.compArrows f g h) k (by simpa using h') =
      G.compArrows f (G.compArrows g k h') (by simpa using h) := by
  ext U a
  exact G.c_assoc _ _ _ _ _

/-- The identities of the sources, followed by a family of arrows, are that family. -/
@[simp]
lemma e_compArrows : G.compArrows (f ≫ G.s ≫ G.e) f (by simp) = f := by
  ext U a
  exact G.e_c _

/-- A family of arrows, followed by the identities of the targets, is that family. -/
@[simp]
lemma compArrows_e : G.compArrows f (f ≫ G.t ≫ G.e) (by simp) = f := by
  ext U a
  exact G.c_e _

/-- A family of arrows, followed by its inverse, is the family of identities of the sources. -/
@[simp]
lemma compArrows_i : G.compArrows f (f ≫ G.i) (by simp) = f ≫ G.s ≫ G.e := by
  ext U a
  exact G.c_i _

/-- The inverse of a family of arrows, followed by the family, is the family of identities of the
targets. -/
@[simp]
lemma i_compArrows : G.compArrows (f ≫ G.i) f (by simp) = f ≫ G.t ≫ G.e := by
  ext U a
  exact G.i_c _

end TauCeti.CategoryTheory.GroupoidObject
