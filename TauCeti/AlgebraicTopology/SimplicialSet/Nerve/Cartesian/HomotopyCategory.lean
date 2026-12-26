/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Paths
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.HomotopyCategory
public import TauCeti.CategoryTheory.MorphismProperty.CartesianGluing

/-!
# The homotopy category of the cartesian nerve

The horizontal and vertical edges form gluing data in the homotopy category of
the cartesian nerve. Under the admissibility and factorization hypotheses of
Liu and Zheng, gluing these assignments provides an inverse to the functor on
homotopy categories induced by the diagonal comparison.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Corollary 0.2.
-/

open CategoryTheory CategoryTheory.Limits SSet SSet.HomotopyCategory
open scoped Simplicial

universe u v

namespace TauCeti

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)
  [E₁.ContainsIdentities] [E₂.ContainsIdentities]

namespace cartesianNerve

/-- The two directions of the cartesian nerve give gluing data in its homotopy category.
The mixed relation comes from the two paths around the same square. -/
@[expose]
public def gluingData :
    MorphismProperty.CartesianGluingData E₁ E₂ (cartesianNerve C E₁ E₂).HomotopyCategory where
  obj X := mk (vertexEquiv.symm X)
  vert f hf := vert E₂ f hf
  horiz f hf := horiz E₁ f hf
  vert_id X := vert_id E₂ X
  horiz_id X := horiz_id E₁ X
  vert_comp f g hf hg hfg := (vert_comp E₂ f g hf hg hfg).symm
  horiz_comp f g hf hg hfg := (horiz_comp E₁ f g hf hg hfg).symm
  comm_of_isPullback h ht hl hr hb := horiz_comp_vert_of_isPullback h ht hl hr hb

private lemma arrowMk_comp_congr {D : Type*} [Category* D] {X Y Z X' Y' Z' : D}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp hf
  obtain ⟨_, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp hg
  rw [(Arrow.mk_inj _ _).mp hf, (Arrow.mk_inj _ _).mp hg]

private lemma map_horiz_comp_vert {X Y Z : C} (q : X ⟶ Z) (p : Z ⟶ Y)
    (hq : E₂ q) (hp : E₁ p) :
    Arrow.mk ((mapHomotopyCategory (cartesianNerveToNerve C E₁ E₂)).map
      (horiz E₁ q hq ≫ vert E₂ p hp)) = Arrow.mk (homMk (nerve.edgeMk (q ≫ p))) := by
  obtain ⟨h⟩ := nerve.nonempty_compStruct_of_homEquiv_comp (e₀₁ := nerve.edgeMk q)
    (e₁₂ := nerve.edgeMk p) (e₀₂ := nerve.edgeMk (q ≫ p))
    (by
      rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk]
      rfl)
  rw [Functor.map_comp]
  refine (arrowMk_comp_congr ?_ ?_).trans (congrArg Arrow.mk (homMk_comp_homMk h))
  · exact Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((horizEdge E₁ q hq).map (cartesianNerveToNerve C E₁ E₂)).toTruncated
      (nerve.edgeMk q).toTruncated (horizEdge_map E₁ q hq)
  · exact Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((vertEdge E₂ p hp).map (cartesianNerveToNerve C E₁ E₂)).toTruncated
      (nerve.edgeMk p).toTruncated (vertEdge_map E₂ p hp)

end cartesianNerve

variable [HasPullbacks C] [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

namespace cartesianNerve

/-- Turn an arrow of the ordinary nerve into a path consisting of a horizontal
edge followed by a vertical edge, using any admissible factorization. -/
@[expose]
public noncomputable def inverseOnHomotopyCategory :
    (nerve C).HomotopyCategory ⥤ (cartesianNerve C E₁ E₂).HomotopyCategory :=
  nerve.fromHomotopyCategory C ⋙ (gluingData C E₁ E₂).glue h₁ h₂ hfac

/-- The inverse on an edge is computed by any horizontal-vertical factorization. -/
public lemma inverseOnHomotopyCategory_map {X Y Z : C} (q : X ⟶ Z) (p : Z ⟶ Y)
    (hq : E₂ q) (hp : E₁ p) :
    (inverseOnHomotopyCategory C E₁ E₂ h₁ h₂ hfac).map (homMk (nerve.edgeMk (q ≫ p))) =
      horiz E₁ q hq ≫ vert E₂ p hp := by
  have h : (nerve.fromHomotopyCategory C).map (homMk (nerve.edgeMk (q ≫ p))) = q ≫ p :=
    (nerve.fromHomotopyCategory_map_homMk C _).trans (nerve.homEquiv_edgeMk (q ≫ p))
  exact (congrArg ((gluingData C E₁ E₂).glue h₁ h₂ hfac).map h).trans
    ((gluingData C E₁ E₂).glue_map_comp h₁ h₂ hfac q p hq hp)

/-- Decomposing the diagonal of a grid recovers its class in the homotopy category. -/
public lemma comp_inverseOnHomotopyCategory :
    mapHomotopyCategory (cartesianNerveToNerve C E₁ E₂) ⋙
      inverseOnHomotopyCategory C E₁ E₂ h₁ h₂ hfac = 𝟭 _ := by
  refine functor_ext_of_edges fun F ↦ ⟨_, _, ofGridEdge F, ofGridEdge_edge F, ?_⟩
  rw [Functor.comp_map, Functor.id_map, mapHomotopyCategory_map_homMk]
  have he := Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((ofGridEdge F).map (cartesianNerveToNerve C E₁ E₂)).toTruncated
    (nerve.edgeMk ((square F).f₁₂ ≫ (square F).f₂₄)).toTruncated
    (cartesianNerveToNerve_app_one F)
  let G := inverseOnHomotopyCategory C E₁ E₂ h₁ h₂ hfac
  refine (congrArg G.mapArrow.obj he).trans ?_
  change Arrow.mk (G.map (homMk (nerve.edgeMk _))) = _
  rw [inverseOnHomotopyCategory_map _ _ _ _ _ _ _ _
    (square_spec F).1 (square_spec F).2.2.1, homMk_ofGridEdge_eq_horiz_comp_vert]
  rfl

/-- The diagonal sends the path of a factorization to its original arrow. -/
public lemma inverseOnHomotopyCategory_comp :
    inverseOnHomotopyCategory C E₁ E₂ h₁ h₂ hfac ⋙
      mapHomotopyCategory (cartesianNerveToNerve C E₁ E₂) = 𝟭 _ := by
  refine functor_ext_of_edges fun s ↦ ?_
  obtain ⟨Z, q, p, hq, hp, e⟩ := hfac (ComposableArrows.hom s)
  refine ⟨_, _, nerve.edgeMk (q ≫ p), ?_, ?_⟩
  · exact (nerve.edgeMk_edge _).trans
      ((congrArg ComposableArrows.mk₁ e).trans (ComposableArrows.mk₁_hom s))
  · rw [Functor.comp_map, Functor.id_map,
      inverseOnHomotopyCategory_map C E₁ E₂ h₁ h₂ hfac q p hq hp]
    exact map_horiz_comp_vert C E₁ E₂ q p hq hp

end cartesianNerve

open cartesianNerve

include h₁ h₂ hfac in
omit [E₁.ContainsIdentities] [E₂.ContainsIdentities] in
/-- Under admissibility and factorization, the comparison of the cartesian nerve
with the ordinary nerve induces an isomorphism of homotopy categories. -/
public theorem cartesianNerveToNerve_isIso_hoFunctor_map :
    IsIso (hoFunctor.map (cartesianNerveToNerve C E₁ E₂)) := by
  have : E₁.ContainsIdentities := by
    constructor
    intro X
    obtain ⟨Z, q, p, _, hp, _⟩ := hfac (𝟙 X)
    have hid : E₁ (𝟙 Z) := (h₁ _ _ hp).mp (by simpa using hp)
    exact E₁.of_isPullback (IsPullback.id_vert q) hid
  have : E₂.ContainsIdentities := by
    constructor
    intro X
    obtain ⟨Z, q, _, hq, _, _⟩ := hfac (𝟙 X)
    exact (h₂ _ _ hq).mp (by simpa using hq)
  exact ⟨⟨(inverseOnHomotopyCategory C E₁ E₂ h₁ h₂ hfac).toCatHom,
    Cat.Hom.ext (comp_inverseOnHomotopyCategory C E₁ E₂ h₁ h₂ hfac),
    Cat.Hom.ext (inverseOnHomotopyCategory_comp C E₁ E₂ h₁ h₂ hfac)⟩⟩

end TauCeti
