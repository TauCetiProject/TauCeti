/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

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

A weaker condition than being an equivalence is that `Over.post P` is representably flat. Then
finitely many factorizations of a morphism to `P.obj S` lift at once
(`CategoryTheory.Over.exists_lift_factorizations_of_flat_post`), and two morphisms over `S` whose
images agree after precomposition with a morphism `Y ⟶ P.obj Z` agree after refining `Z`
(`CategoryTheory.Over.exists_comp_eq_comp_of_flat_post`). This is the case on every slice if `D`
has pullbacks and `P` preserves them (`CategoryTheory.Over.representablyFlat_post`), for instance
for the base change functors `T ↦ X ×_B T`.

If `G ⋙ H` induces an equivalence on the slice over `X` and `H` one on the slice over `G.obj X`,
then `G` induces an equivalence on the slice over `X`
(`CategoryTheory.Functor.isEquivalence_post_of_comp`).
-/

public section

universe v₂ v₁ u₂ u₁

namespace CategoryTheory.Over

open Limits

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

/-- If `Over.post P` is representably flat on the slice over `S`, finitely many factorizations
`u k ≫ P.map (z' k) = q` of a morphism `q : Y ⟶ P.obj S` lift at once: `q` factors through the image
of some `z : Z ⟶ S`, by a morphism `g : Y ⟶ P.obj Z` such that each `u k` is `g` followed by the
image of a morphism `Z ⟶ Z' k` over `S`. -/
lemma exists_lift_factorizations_of_flat_post [RepresentablyFlat (Over.post (X := S) P)] {Y : C}
    (q : Y ⟶ P.obj S) {κ : Type*} [Finite κ] {Z' : κ → D} (z' : ∀ k, Z' k ⟶ S)
    (u : ∀ k, Y ⟶ P.obj (Z' k)) (hu : ∀ k, u k ≫ P.map (z' k) = q) :
    ∃ (Z : D) (z : Z ⟶ S) (g : Y ⟶ P.obj Z), g ≫ P.map z = q ∧
      ∀ k, ∃ v : Z ⟶ Z' k, v ≫ z' k = z ∧ g ≫ P.map v = u k := by
  classical
  have := Fintype.ofFinite κ
  let A (k : κ) : StructuredArrow (Over.mk q) (Over.post (X := S) P) :=
    StructuredArrow.mk (Y := Over.mk (z' k)) (Over.homMk (u k) (hu k))
  obtain ⟨W, hW⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image A)
  refine ⟨W.right.left, W.right.hom, W.hom.left, Over.w W.hom, fun k ↦ ?_⟩
  obtain ⟨φ⟩ := hW (Finset.mem_image_of_mem A (Finset.mem_univ k))
  exact ⟨φ.right.left, Over.w φ.right, congrArg CommaMorphism.left (StructuredArrow.w φ)⟩

/-- If `Over.post P` is representably flat on the slice over `S`, and the images under `P` of two
morphisms `v w : Z ⟶ Z'` over `S` agree after precomposition with `g : Y ⟶ P.obj Z`, then `g`
factors through the image of a morphism `e : W ⟶ Z` with `e ≫ v = e ≫ w`. -/
lemma exists_comp_eq_comp_of_flat_post [RepresentablyFlat (Over.post (X := S) P)] {Y : C}
    {Z Z' : D} (z' : Z' ⟶ S) {v w : Z ⟶ Z'} (h : v ≫ z' = w ≫ z') (g : Y ⟶ P.obj Z)
    (hg : g ≫ P.map v = g ≫ P.map w) :
    ∃ (W : D) (e : W ⟶ Z) (g' : Y ⟶ P.obj W), g' ≫ P.map e = g ∧ e ≫ v = e ≫ w := by
  let A : StructuredArrow (Over.mk (g ≫ P.map (w ≫ z'))) (Over.post (X := S) P) :=
    StructuredArrow.mk (Y := Over.mk (w ≫ z')) (Over.homMk g rfl)
  let B : StructuredArrow (Over.mk (g ≫ P.map (w ≫ z'))) (Over.post (X := S) P) :=
    StructuredArrow.mk (Y := Over.mk z') (Over.homMk (g ≫ P.map w) (by simp))
  let φ : A ⟶ B := StructuredArrow.homMk (Over.homMk v h) (by ext; exact hg)
  let ψ : A ⟶ B := StructuredArrow.homMk (Over.homMk w rfl) (by ext; rfl)
  exact ⟨_, (IsCofiltered.eqHom φ ψ).right.left, (IsCofiltered.eq φ ψ).hom.left,
    congrArg CommaMorphism.left (StructuredArrow.w (IsCofiltered.eqHom φ ψ)),
    congrArg (fun χ ↦ χ.right.left) (IsCofiltered.eq_condition φ ψ)⟩

/-- If `D` has pullbacks and `P : D ⥤ C` preserves them, the functors that `P` induces on slices are
representably flat. -/
instance representablyFlat_post [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan P] :
    RepresentablyFlat (Over.post (X := S) P) := by
  have : HasFiniteLimits (Over S) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesLimitsOfShape WalkingCospan (Over.post (X := S) P ⋙ Over.forget _) := by
    rw [Over.post_forget_eq_forget_comp]
    infer_instance
  have := preservesLimitsOfShape_of_reflects_of_preserves (J := WalkingCospan)
    (Over.post (X := S) P) (Over.forget _)
  -- The final object `S` of `Over S` is sent to the final object `P.obj S` of `Over (P.obj S)`.
  have : PreservesLimit (Functor.empty.{0} (Over S)) (Over.post (X := S) P) :=
    preservesLimit_of_preserves_limit_cone Over.mkIdTerminal <|
      (isLimitMapConeEmptyConeEquiv _ _).symm <|
        Over.mkIdTerminal.ofIso (Over.isoMk (Iso.refl _))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (Over.post (X := S) P)
  have := preservesFiniteLimits_of_preservesTerminal_and_pullbacks (Over.post (X := S) P)
  exact flat_of_preservesFiniteLimits _

end CategoryTheory.Over

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (G : C ⥤ D)

/-- If `G ⋙ H` is an equivalence on the slice over `X` and `H` is one on the slice over `G.obj X`,
then `G` is an equivalence on the slice over `X`. -/
theorem isEquivalence_post_of_comp (H : D ⥤ E) (X : C)
    [(Over.post (X := G.obj X) H).IsEquivalence] [(Over.post (X := X) (G ⋙ H)).IsEquivalence] :
    (Over.post (X := X) G).IsEquivalence := by
  have : (Over.post (X := X) G ⋙ Over.post (X := G.obj X) H).IsEquivalence := by
    rw [← Over.post_comp]
    infer_instance
  exact isEquivalence_of_comp_right _ (Over.post (X := G.obj X) H)

end CategoryTheory.Functor
