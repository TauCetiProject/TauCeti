/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Lifting morphisms along a functor through its functors on slices

A functor `P : D ⥤ C` induces, for each `S : D`, the functor
`Over.post P : Over S ⥤ Over (P.obj S)`. This file restates essential surjectivity, fullness and
faithfulness of this functor in terms of objects and morphisms of `C` and `D`, without mentioning
the slices:

* if it is essentially surjective, every morphism to `P.obj S` is, up to an isomorphism of its
  source, the image of a morphism to `S`
  (`CategoryTheory.Over.exists_iso_hom_comp_eq_map_of_essSurj_post`);
* if it is full, a morphism `P.obj Z ⟶ P.obj Z'` over `P.obj S` is the image of a morphism
  `Z ⟶ Z'` over `S` (`CategoryTheory.Over.exists_comp_eq_and_map_eq_of_full_post`);
* if it is faithful, morphisms over `S` with the same image under `P` are equal
  (`CategoryTheory.Over.eq_of_map_eq_of_faithful_post`).

The first two combine to lift all the factorizations of a morphism to `P.obj S` at once
(`CategoryTheory.Over.exists_lift_factorizations`).
-/

public section

universe v₂ v₁ u₂ u₁

namespace CategoryTheory.Over

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {P : D ⥤ C} {S : D}

/-- If `Over.post P` is essentially surjective on the slice over `S`, every morphism to `P.obj S`
is, up to an isomorphism of its source, the image of a morphism to `S`. -/
lemma exists_iso_hom_comp_eq_map_of_essSurj_post [(Over.post (X := S) P).EssSurj] {Y : C}
    (q : Y ⟶ P.obj S) :
    ∃ (Z : D) (z : Z ⟶ S) (e : P.obj Z ≅ Y), e.hom ≫ q = P.map z :=
  let e := (Over.post (X := S) P).objObjPreimageIso (Over.mk q)
  ⟨_, _, (Over.forget _).mapIso e, Over.w e.hom⟩

/-- If `Over.post P` is full on the slice over `S`, a morphism `P.obj Z ⟶ P.obj Z'` over `P.obj S`
is the image of a morphism `Z ⟶ Z'` over `S`. -/
lemma exists_comp_eq_and_map_eq_of_full_post [(Over.post (X := S) P).Full] {Z Z' : D} (z : Z ⟶ S)
    (z' : Z' ⟶ S) (u : P.obj Z ⟶ P.obj Z') (hu : u ≫ P.map z' = P.map z) :
    ∃ v : Z ⟶ Z', v ≫ z' = z ∧ P.map v = u := by
  obtain ⟨w, hw⟩ := (Over.post (X := S) P).map_surjective
    (Over.homMk u hu : (Over.post P).obj (Over.mk z) ⟶ (Over.post P).obj (Over.mk z'))
  exact ⟨w.left, Over.w w, congrArg CommaMorphism.left hw⟩

/-- If `Over.post P` is faithful on the slice over `S`, two morphisms `Z ⟶ Z'` over `S` with the
same image under `P` are equal. -/
lemma eq_of_map_eq_of_faithful_post [(Over.post (X := S) P).Faithful] {Z Z' : D} (z' : Z' ⟶ S)
    {v w : Z ⟶ Z'} (h : v ≫ z' = w ≫ z') (h' : P.map v = P.map w) : v = w :=
  congrArg CommaMorphism.left ((Over.post (X := S) P).map_injective
    (a₁ := (Over.homMk v h : Over.mk (w ≫ z') ⟶ Over.mk z')) (a₂ := Over.homMk w rfl)
    (by ext; exact h'))

/-- If `Over.post P` is essentially surjective and full on the slice over `S`, every morphism
`q : Y ⟶ P.obj S` factors through the image of some `z : Z ⟶ S`, by a morphism `g : Y ⟶ P.obj Z`
through which every factorization of `q` through the image of a morphism `z' : Z' ⟶ S` lifts: it is
`g` followed by the image of a morphism `Z ⟶ Z'` over `S`. -/
lemma exists_lift_factorizations [(Over.post (X := S) P).EssSurj] [(Over.post (X := S) P).Full]
    {Y : C} (q : Y ⟶ P.obj S) :
    ∃ (Z : D) (z : Z ⟶ S) (g : Y ⟶ P.obj Z), g ≫ P.map z = q ∧
      ∀ ⦃Z' : D⦄ ⦃z' : Z' ⟶ S⦄ (u : Y ⟶ P.obj Z'), u ≫ P.map z' = q →
        ∃ v : Z ⟶ Z', v ≫ z' = z ∧ g ≫ P.map v = u := by
  obtain ⟨Z, z, e, hz⟩ := exists_iso_hom_comp_eq_map_of_essSurj_post q
  refine ⟨Z, z, e.inv, by rw [← hz, e.inv_hom_id_assoc], fun Z' z' u hu ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := exists_comp_eq_and_map_eq_of_full_post z z' (e.hom ≫ u) (by
    rw [Category.assoc, hu, hz])
  exact ⟨v, hv, by rw [hv', e.inv_hom_id_assoc]⟩

end CategoryTheory.Over
