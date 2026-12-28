/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Inclusions, maps and direct images of subobjects

`CategoryTheory.Subobject.ofLEArrowIso` identifies the inclusion of two subobjects
presented by monomorphisms with the given map between their sources.

Congruence, `ofLE`-factorisation, and identity lemmas for `Subobject.map` and `Subobject.exists`.
-/

public section

open CategoryTheory

namespace CategoryTheory.Subobject

universe v u

variable {C : Type u} [Category.{v} C]

/-- `Subobject.map` depends only on the morphism up to equality. -/
theorem map_congr {X Y : C} {f g : X ⟶ Y} [Mono f] [Mono g] (h : f = g) (S : Subobject X) :
    (Subobject.map f).obj S = (Subobject.map g).obj S := by subst h; rfl

/-- Mapping `Subobject.mk (Subobject.ofLE B Z h)` along `Z.arrow` recovers `B`. -/
@[simp]
theorem map_mk_ofLE {A : C} {B Z : Subobject A} (h : B ≤ Z) :
    (Subobject.map Z.arrow).obj (Subobject.mk (Subobject.ofLE B Z h)) = B := by
  rw [Subobject.map_mk]; exact Subobject.mk_eq_of_comm _ (Iso.refl _) (by simp)

/-- Mapping along `S.arrow` factors via `Subobject.ofLE S T h` and `T.arrow`. -/
theorem map_arrow_eq_map_ofLE {A : C} {S T : Subobject A} (h : S ≤ T) (U : Subobject (S : C)) :
    (Subobject.map S.arrow).obj U =
      (Subobject.map T.arrow).obj ((Subobject.map (Subobject.ofLE S T h)).obj U) := by
  rw [← Subobject.map_comp]; exact map_congr (Subobject.ofLE_arrow h).symm U

/-- The direct image functor along `𝟙 X` fixes every subobject. -/
@[simp]
theorem exists_id [Limits.HasImages C] {X : C} (S : Subobject X) :
    (Subobject.exists (𝟙 X)).obj S = S := by rw [Subobject.exists_iso_map, Subobject.map_id]

section

variable {A B X : C} (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j] (f : A ⟶ B) (hf : f ≫ j = i)

/-- In the presentations by `i` and `j`, inclusion acts by the map `f` over `X`. -/
@[reassoc]
lemma ofLE_mk_comp_underlyingIso_hom :
    ofLE (mk i) (mk j) (mk_le_mk_of_comm f hf) ≫ (underlyingIso j).hom =
      (underlyingIso i).hom ≫ f :=
  (Iso.eq_comp_inv _).1 ((ofLE_mk_le_mk_of_comm f hf).trans (Category.assoc _ _ _).symm)

/-- The inclusion of subobjects presented by `i` and `j`, as an arrow, is isomorphic to `f`. -/
noncomputable def ofLEArrowIso :
    Arrow.mk (ofLE (mk i) (mk j) (mk_le_mk_of_comm f hf)) ≅ Arrow.mk f :=
  Arrow.isoMk (underlyingIso i) (underlyingIso j) (ofLE_mk_comp_underlyingIso_hom i j f hf).symm

@[simp]
lemma ofLEArrowIso_hom_left :
    (ofLEArrowIso i j f hf).hom.left = (underlyingIso i).hom := (rfl)

@[simp]
lemma ofLEArrowIso_hom_right :
    (ofLEArrowIso i j f hf).hom.right = (underlyingIso j).hom := (rfl)

@[simp]
lemma ofLEArrowIso_inv_left :
    (ofLEArrowIso i j f hf).inv.left = (underlyingIso i).inv := (rfl)

@[simp]
lemma ofLEArrowIso_inv_right :
    (ofLEArrowIso i j f hf).inv.right = (underlyingIso j).inv := (rfl)

end

end CategoryTheory.Subobject
