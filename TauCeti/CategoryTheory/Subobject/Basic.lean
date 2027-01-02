/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Subobject inclusions, direct images and quotients

`CategoryTheory.Subobject.ofLEArrowIso` identifies the inclusion of two subobjects
presented by monomorphisms with the given map between their sources.

Congruence, `ofLE`-factorisation, and identity lemmas for `Subobject.map` and `Subobject.exists`,
criteria for `Subobject.mk f ≤ Subobject.mk g` and for equality, and a description of
`Subobject (op X)` by the quotients of `X`, that is, the epimorphisms out of `X` up to isomorphism
under `X`.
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

/-- For monomorphisms `f` and `g` into `X`, the subobject given by `f` lies below the one given by
`g` exactly when `f` factors through `g`. -/
theorem mk_le_mk_iff {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ X) [Mono f] [Mono g] :
    Subobject.mk f ≤ Subobject.mk g ↔ ∃ r : Y ⟶ Z, r ≫ g = f :=
  ⟨fun h ↦ ⟨ofMkLEMk f g h, ofMkLEMk_comp h⟩, fun ⟨r, hr⟩ ↦ mk_le_mk_of_comm r hr⟩

/-- Two monomorphisms into `X` give the same subobject exactly when their sources are isomorphic
over `X`. -/
theorem mk_eq_mk_iff {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ X) [Mono f] [Mono g] :
    Subobject.mk f = Subobject.mk g ↔ ∃ e : Y ≅ Z, e.hom ≫ g = f :=
  ⟨fun h ↦ ⟨isoOfMkEqMk f g h, by rw [isoOfMkEqMk_hom, ofMkLEMk_comp]⟩,
    fun ⟨e, he⟩ ↦ mk_eq_mk_of_comm f g e he⟩

/-- Every subobject of `X` in the opposite category is given by a quotient of `X`, that is, by an
epimorphism out of `X`. -/
theorem exists_mk_op_eq {X : C} (P : Subobject (Opposite.op X)) :
    ∃ (Y : C) (p : X ⟶ Y) (_ : Epi p), Subobject.mk p.op = P := by
  obtain ⟨Y, f, _, rfl⟩ := P.mk_surjective
  exact ⟨Y.unop, f.unop, inferInstance, by simp only [Quiver.Hom.op_unop]⟩

/-- For epimorphisms `p` and `q` out of `X`, the subobject of `X` in the opposite category given by
`p` lies below the one given by `q` exactly when `p` factors through `q`. -/
theorem mk_op_le_mk_op_iff {X Y Z : C} (p : X ⟶ Y) (q : X ⟶ Z) [Epi p] [Epi q] :
    Subobject.mk p.op ≤ Subobject.mk q.op ↔ ∃ r : Z ⟶ Y, q ≫ r = p := by
  rw [mk_le_mk_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.unop, Quiver.Hom.op_inj hr⟩, fun ⟨r, hr⟩ ↦ ⟨r.op, by rw [← op_comp, hr]⟩⟩

/-- Two epimorphisms out of `X` give the same subobject of `X` in the opposite category exactly when
their targets are isomorphic under `X`. -/
theorem mk_op_eq_mk_op_iff {X Y Z : C} (p : X ⟶ Y) (q : X ⟶ Z) [Epi p] [Epi q] :
    Subobject.mk p.op = Subobject.mk q.op ↔ ∃ e : Y ≅ Z, p ≫ e.hom = q := by
  rw [eq_comm, mk_eq_mk_iff]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e.unop, Quiver.Hom.op_inj (by
    rw [op_comp, Iso.unop_hom, Quiver.Hom.op_unop, he])⟩, fun ⟨e, he⟩ ↦ ⟨e.op, by simp [← he]⟩⟩

end CategoryTheory.Subobject
