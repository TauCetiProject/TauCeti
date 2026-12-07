/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Restricting elements of a subfunctor along a composite

For a subfunctor `G` of `F : C ⥤ Type w`, if `F.map f x` lies in `G` then so does `F.map h x`
whenever `f ≫ g = h`, and mapping the element `F.map f x` of `G` along `g` gives `F.map h x`. The
composite is passed as an equation, so callers whose composite is only definitionally `f ≫ g`
(for instance through `op`) can supply the identification explicitly.
-/

public section

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {F : C ⥤ Type*}

/-- If `F.map f x` lies in `G` and `f ≫ g = h`, then `F.map h x` lies in `G`. -/
lemma map_mem_of_comp_eq (G : Subfunctor F) {X Y Z : C} {x : F.obj X} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (hfg : f ≫ g = h) (hx : F.map f x ∈ G.obj Y) : F.map h x ∈ G.obj Z := by
  rw [← hfg, F.map_comp_apply]
  exact G.map g hx

/-- Mapping the element `F.map f x` of `G` along `g` gives `F.map h x`, for `f ≫ g = h`. -/
lemma toFunctor_map_mk_of_comp_eq (G : Subfunctor F) {X Y Z : C} {x : F.obj X} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h) (hx : F.map f x ∈ G.obj Y) :
    G.toFunctor.map g ⟨F.map f x, hx⟩ = ⟨F.map h x, G.map_mem_of_comp_eq hfg hx⟩ := by
  subst hfg
  apply Subtype.ext
  simp

end CategoryTheory.Subfunctor
