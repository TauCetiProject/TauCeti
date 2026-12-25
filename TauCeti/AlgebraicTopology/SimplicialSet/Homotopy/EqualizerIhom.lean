/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Equalizer
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

/-!
# Diagrams in a lax equalizer

For arbitrary simplicial sets, forming a homotopy equalizer commutes with applying
the internal Hom out of a fixed simplicial set `K`. On quasicategories this computes
the coherent diagrams of shape `K` in the lax equalizer of Nikolaus and Scholze,
*On topological cyclic homology*, Definition II.1.4. A diagram consists of a diagram
in the source together with a transformation between its two images.

The key point is that the exchange of the two internal Hom parameters sends the
endpoint map of the original pair to the endpoint map of the induced pair. The
resulting comparison respects both projections, including the full family of arrows.
-/

public section

open CategoryTheory BraidedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Limits Simplicial

universe u

namespace SSet.homotopyEqualizer

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A A' B B' X : C}

/-- Uncurrying both variables of an exchanged family amounts to braiding the two
parameters, leaving the indexing object untouched. -/
private lemma uncurry_uncurry_comp_ihomCompIhomIso_hom_app {P : C} [Closed A] [Closed B]
    (h : P ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry (h ≫ (ihomCompIhomIso A B).hom.app X)) =
      (α_ B A P).inv ≫ (β_ B A).hom ▷ P ≫ (α_ A B P).hom ≫ uncurry (uncurry h) := by
  rw [uncurry_natural_left, uncurry_natural_left, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_curry, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, ← uncurry_eq]

/-- Naturality of the exchange in its first exponent. -/
private lemma ihom_map_pre_app_comp_ihomCompIhomIso_hom_app [Closed A] [Closed A']
    (i : A' ⟶ A) (B X : C) [Closed B] :
    (ihom B).map ((pre i).app X) ≫ (ihomCompIhomIso A' B).hom.app X =
      (ihomCompIhomIso A B).hom.app X ≫ (pre i).app ((ihom B).obj X) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCompIhomIso_hom_app, uncurry_ihom_map,
    uncurry_pre_app, uncurry_pre_app, uncurry_natural_left, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc,
    uncurry_eq]

/-- Naturality of the exchange in its second exponent. -/
private lemma pre_app_comp_ihomCompIhomIso_hom_app [Closed B] [Closed B']
    (i : B' ⟶ B) (A X : C) [Closed A] :
    (pre i).app ((ihom A).obj X) ≫ (ihomCompIhomIso A B').hom.app X =
      (ihomCompIhomIso A B).hom.app X ≫ (ihom A).map ((pre i).app X) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCompIhomIso_hom_app, uncurry_pre,
    uncurry_natural_left, uncurry_natural_right, uncurry_pre_app, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_curry, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, uncurry_eq]

end

variable {A X : SSet.{u}} (f g : A ⟶ X) (K : SSet.{u})

/-- Exchanging the diagram and boundary variables preserves both endpoints. -/
lemma ihom_map_pathEndpoints :
    (ihom K).map (pathEndpoints f g) ≫ (ihomCompIhomIso (∂Δ[1] : SSet.{u}) K).hom.app X =
      pathEndpoints ((ihom K).map f) ((ihom K).map g) := by
  apply uncurry_injective
  apply boundary.hom_ext_whiskerRight
  intro i
  rw [pathEndpoints_face]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_uncurry_comp_ihomCompIhomIso_hom_app,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    uncurry_ihom_map, uncurry_natural_left, ← whisker_exchange_assoc, pathEndpoints_face,
    whiskerLeft_snd_assoc]
  have h (Y : SSet.{u}) : (α_ K Δ[0] Y).inv ≫ (β_ K Δ[0]).hom ▷ Y ≫
      (α_ Δ[0] K Y).hom ≫ snd _ _ = K ◁ snd _ _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [reassoc_of% h]
  fin_cases i <;> simp [uncurry_natural_left, uncurry_ihom_map]

/-- The diagram of internal Homs is itself a pullback along restriction to the endpoints. -/
lemma isPullback_ihom :
    IsPullback ((ihom K).map (parameter f g))
      ((ihom K).map (path f g) ≫ (ihomCompIhomIso Δ[1] K).hom.app X)
      (pathEndpoints ((ihom K).map f) ((ihom K).map g))
      ((pre ∂Δ[1].ι).app ((ihom K).obj X)) := by
  refine ((ihom K).map_isPullback (isPullback f g).flip).of_iso (.refl _) (.refl _)
    ((ihomCompIhomIso Δ[1] K).app X) ((ihomCompIhomIso (∂Δ[1] : SSet.{u}) K).app X)
    (by simp) (by simp) ?_ ?_
  · simpa using ihom_map_pathEndpoints f g K
  · exact ihom_map_pre_app_comp_ihomCompIhomIso_hom_app ∂Δ[1].ι K X

/-- A diagram in the lax equalizer is a diagram together with a transformation
between its two images. This comparison is an isomorphism of simplicial sets. -/
noncomputable def ihomIso :
    (ihom K).obj (homotopyEqualizer f g) ≅
      homotopyEqualizer ((ihom K).map f) ((ihom K).map g) :=
  (isPullback_ihom f g K).isoIsPullback _ _ (isPullback _ _).flip

@[reassoc (attr := simp)]
lemma ihomIso_hom_parameter :
    (ihomIso f g K).hom ≫ parameter ((ihom K).map f) ((ihom K).map g) =
      (ihom K).map (parameter f g) :=
  (isPullback_ihom f g K).isoIsPullback_hom_fst _ _ (isPullback _ _).flip

@[reassoc (attr := simp)]
lemma ihomIso_hom_path :
    (ihomIso f g K).hom ≫ path ((ihom K).map f) ((ihom K).map g) =
      (ihom K).map (path f g) ≫ (ihomCompIhomIso Δ[1] K).hom.app X :=
  (isPullback_ihom f g K).isoIsPullback_hom_snd _ _ (isPullback _ _).flip

/-- Restricting the shape of a diagram restricts its parameter and its arrow family. -/
@[reassoc]
lemma ihomIso_hom_naturality {L : SSet.{u}} (i : L ⟶ K) :
    (pre i).app (homotopyEqualizer f g) ≫ (ihomIso f g L).hom =
      (ihomIso f g K).hom ≫ map ((pre i).app A) ((pre i).app X)
        ((pre i).naturality f) ((pre i).naturality g) := by
  apply hom_ext
  · rw [Category.assoc, ihomIso_hom_parameter, Category.assoc, map_parameter,
      ihomIso_hom_parameter_assoc, pre_comm_ihom_map]
  · rw [Category.assoc, ihomIso_hom_path, Category.assoc, map_path,
      ihomIso_hom_path_assoc, ← Category.assoc, pre_comm_ihom_map, Category.assoc,
      pre_app_comp_ihomCompIhomIso_hom_app]

variable {f g} {B Y : SSet.{u}} {f' g' : B ⟶ Y}

/-- A commuting pair of squares acts on diagrams by transforming their parameters
and their arrows. -/
@[reassoc]
lemma ihomIso_hom_map (u : A ⟶ B) (v : X ⟶ Y) (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g') :
    (ihom K).map (map u v hf hg) ≫ (ihomIso f' g' K).hom =
      (ihomIso f g K).hom ≫ map ((ihom K).map u) ((ihom K).map v)
        (by rw [← Functor.map_comp, hf, Functor.map_comp])
        (by rw [← Functor.map_comp, hg, Functor.map_comp]) := by
  apply hom_ext
  · rw [Category.assoc, ihomIso_hom_parameter, Category.assoc, map_parameter,
      ihomIso_hom_parameter_assoc, ← Functor.map_comp, map_parameter, Functor.map_comp]
  · rw [Category.assoc, ihomIso_hom_path, Category.assoc, map_path, ihomIso_hom_path_assoc,
      ← Category.assoc, ← Functor.map_comp, map_path, Functor.map_comp, Category.assoc]
    exact congrArg ((ihom K).map (path f g) ≫ ·) ((ihomCompIhomIso Δ[1] K).hom.naturality v)

end SSet.homotopyEqualizer
