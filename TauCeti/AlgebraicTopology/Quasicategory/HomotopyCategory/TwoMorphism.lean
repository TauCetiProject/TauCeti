/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# 2-morphisms of quasicategories represented by homotopies

A simplicial homotopy between maps of quasicategories represents a 2-morphism in the bicategory
`SSet.QCat.bicategory`, and every 2-morphism is represented in this way. This file describes the
operations of the bicategory on represented 2-morphisms. The associators of this bicategory are
identities, since composition of simplicial maps is strictly associative.

## Main declarations

* `SSet.QCat.associator_hom_eq_id`, `SSet.QCat.associator_inv_eq_id`: the associators of the
  bicategory of quasicategories are identities.
* `SSet.QCat.whiskerRight_base_eq`, `SSet.QCat.whiskerLeft_base_eq`: whiskering of a 2-morphism
  given by an edge of the internal hom.
* `SSet.Homotopy.homotopyClass₂`: the 2-morphism represented by a simplicial homotopy.
* `SSet.Homotopy.homotopyClass₂_surjective`: every 2-morphism is represented by a homotopy.
* `SSet.Homotopy.homotopyClass₂_postcomp`, `SSet.Homotopy.homotopyClass₂_precomp`: whiskering
  is given by postcomposition and precomposition of homotopies.
* `SSet.Homotopy.homotopyClass₂_eq_iff`: two homotopies represent the same 2-morphism exactly
  when their edges have the same class in the homotopy category of the functor quasicategory.
* `SSet.Homotopy.homotopyClass₂_comp_eq_iff`: vertical composition is composition of these
  edge classes.
* `SSet.Homotopy.homotopyClass₂_eq_id`, `SSet.Homotopy.homotopyClass₂_comp_eq_id_iff`: a constant
  homotopy represents the identity, and the resulting criterion for a vertical composite to be
  the identity.
* `SSet.Homotopy.homotopyClass₂_comp_eq_of_h_eq`: composition with a constant homotopy whose
  ends are only propositionally equal does not change the class.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

namespace QCat

variable {X Y Z : QCat.{u}}

open Bicategory in
/-- The associators of the bicategory of quasicategories are identities. -/
lemma associator_hom_eq_id {W : QCat.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (α_ f g h).hom = 𝟙 (f ≫ g ≫ h) := by
  -- Associativity of the underlying simplicial maps is definitional.
  erw [Strict.associator_eqToIso, eqToIso.hom]
  rfl

open Bicategory in
/-- The inverses of the associators of the bicategory of quasicategories are identities. -/
lemma associator_inv_eq_id {W : QCat.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (α_ f g h).inv = 𝟙 (f ≫ g ≫ h) := by
  -- Associativity of the underlying simplicial maps is definitional.
  erw [Strict.associator_eqToIso, eqToIso.inv]
  rfl

/-- The base edge class of right whiskering is obtained by postcomposition. -/
lemma whiskerRight_base_eq {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z)
    (e : Edge (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))
      (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f'.hom)))
    (he : α.base = eqToHom rfl ≫ HomotopyCategory.homMk e ≫ eqToHom rfl) :
    (Bicategory.whiskerRight α g).base =
      eqToHom rfl ≫ HomotopyCategory.homMk (e.map ((ihom X.obj).map g.hom)) ≫ eqToHom rfl := by
  -- Expose the horizontal composition in the underlying enriched category.
  change (CatEnrichedOrdinary.hComp α (𝟙 g)).base = _
  refine (CatEnrichedOrdinary.base_mk _).trans ?_
  simp only [he]
  -- The transported composition acts on the product of the edge and the degenerate edge at `g`.
  rfl

/-- The base edge class of left whiskering is obtained by composing with a degenerate edge. -/
lemma whiskerLeft_base_eq (f : X ⟶ Y) {g g' : Y ⟶ Z} (α : g ⟶ g')
    (e : Edge (unitHomEquiv ((ihom Y.obj).obj Z.obj) (eHomEquiv SSet g.hom))
      (unitHomEquiv ((ihom Y.obj).obj Z.obj) (eHomEquiv SSet g'.hom)))
    (he : α.base = eqToHom rfl ≫ HomotopyCategory.homMk e ≫ eqToHom rfl) :
    (Bicategory.whiskerLeft f α).base =
      eqToHom rfl ≫ HomotopyCategory.homMk
        (((Edge.id (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))).tensor e).map
          (eComp SSet X.obj Y.obj Z.obj)) ≫ eqToHom rfl := by
  -- Expose the horizontal composition in the underlying enriched category.
  change (CatEnrichedOrdinary.hComp (𝟙 f) α).base = _
  refine (CatEnrichedOrdinary.base_mk _).trans ?_
  simp only [he]
  -- The transported composition acts on the product of the degenerate edge at `f` and the edge.
  rfl

end QCat

namespace Homotopy

open QCat

variable {X Y Z : QCat.{u}} {f g h : X ⟶ Y}

/-- The 2-morphism represented by a simplicial homotopy. -/
noncomputable def homotopyClass₂ (H : Homotopy f.hom g.hom) : f ⟶ g :=
  CatEnrichedOrdinary.Hom.mk (eqToHom (homEquiv_eq_mk f) ≫
    HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
      eqToHom (homEquiv_eq_mk g).symm)

@[simp]
lemma homotopyClass₂_base (H : Homotopy f.hom g.hom) : (homotopyClass₂ H).base =
    eqToHom (homEquiv_eq_mk f) ≫ HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
      eqToHom (homEquiv_eq_mk g).symm :=
  CatEnrichedOrdinary.base_mk _

/-- Each 2-morphism of quasicategories can be represented by a simplicial homotopy. -/
lemma homotopyClass₂_surjective : Function.Surjective (homotopyClass₂ (f := f) (g := g)) := by
  intro α
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective (X := (ihom X.obj).obj Y.obj)
    (eqToHom (homEquiv_eq_mk f).symm ≫ α.base ≫ eqToHom (homEquiv_eq_mk g))
  refine ⟨ihomEdgeEquiv _ _ e, ?_⟩
  apply CatEnrichedOrdinary.Hom.ext
  rw [homotopyClass₂_base, Equiv.symm_apply_apply]
  have hα : α.base = (eqToHom (homEquiv_eq_mk f) ≫ HomotopyCategory.homMk e) ≫
      eqToHom (homEquiv_eq_mk g).symm :=
    (comp_eqToHom_iff _ _ _).1 ((eqToHom_comp_iff _ _ _).1 he.symm)
  exact (Category.assoc _ _ _).symm.trans hα.symm

-- `eHomEquiv SSet` is by definition the currying `curry'` of the closed structure, so
-- `ihomObj₀Equiv_symm_eq_unitHomEquiv` identifies the endpoints below.
/-- The homotopy representing a 2-morphism, expressed at the vertices of the enriched hom. -/
private noncomputable def edgeUnit (H : Homotopy f.hom g.hom) :
    Edge (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))
      (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet g.hom)) :=
  ((ihomEdgeEquiv f.hom g.hom).symm H).ofEq
    (ihomObj₀Equiv_symm_eq_unitHomEquiv f.hom) (ihomObj₀Equiv_symm_eq_unitHomEquiv g.hom)

private lemma edgeUnit_edge_eq (H : Homotopy f.hom g.hom) :
    (edgeUnit H).edge = ((ihomEdgeEquiv f.hom g.hom).symm H).edge :=
  Edge.ofEq_edge _ (ihomObj₀Equiv_symm_eq_unitHomEquiv f.hom)
    (ihomObj₀Equiv_symm_eq_unitHomEquiv g.hom)

private lemma edgeUnit_edge (H : Homotopy f.hom g.hom) :
    (edgeUnit H).edge = SSet.yonedaEquiv (MonoidalClosed.curry H.h) :=
  (edgeUnit_edge_eq H).trans (ihomEdgeEquiv_symm_apply_edge f.hom g.hom H)

private lemma homotopyClass₂_base_unit (H : Homotopy f.hom g.hom) :
    (homotopyClass₂ H).base = eqToHom rfl ≫ HomotopyCategory.homMk (edgeUnit H) ≫ eqToHom rfl := by
  rw [homotopyClass₂_base]
  exact HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom _ _ (edgeUnit_edge_eq H).symm _ _ _ _

/-- Right whiskering of a 2-morphism represented by a homotopy is postcomposition
of the homotopy. -/
lemma homotopyClass₂_postcomp (H : Homotopy f.hom g.hom) (k : Y ⟶ Z) :
    homotopyClass₂ (f := f ≫ k) (g := g ≫ k) (H.postcomp k.hom) =
      Bicategory.whiskerRight (homotopyClass₂ H) k := by
  apply CatEnrichedOrdinary.Hom.ext
  -- The enriched hom and bicategory hom instances agree after unfolding.
  erw [homotopyClass₂_base_unit, whiskerRight_base_eq _ _ _ (homotopyClass₂_base_unit H)]
  apply HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom
  -- The edges live in the underlying simplicial internal hom.
  erw [edgeUnit_edge, Edge.map_edge, edgeUnit_edge_eq, ihom_map_app_ihomEdgeEquiv_symm_edge,
    Homotopy.postcomp_h]

/-- Left whiskering of a 2-morphism represented by a homotopy is precomposition
of the homotopy. -/
lemma homotopyClass₂_precomp (H : Homotopy f.hom g.hom) (k : Z ⟶ X) :
    homotopyClass₂ (f := k ≫ f) (g := k ≫ g) (H.precomp k.hom) =
      Bicategory.whiskerLeft k (homotopyClass₂ H) := by
  apply CatEnrichedOrdinary.Hom.ext
  -- The enriched hom and bicategory hom instances agree after unfolding.
  erw [homotopyClass₂_base_unit, whiskerLeft_base_eq _ _ _ (homotopyClass₂_base_unit H)]
  apply HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom
  -- Normalize the curried edge in the underlying simplicial internal hom.
  erw [edgeUnit_edge, Homotopy.precomp_h, ← curry_pre_app]
  -- Precomposition is composition with the constant simplex at the precomposing functor.
  rw [SSet.yonedaEquiv_comp]
  have hw : ((Edge.id (unitHomEquiv ((ihom Z.obj).obj X.obj) (eHomEquiv SSet k.hom))).tensor
      (edgeUnit H)).edge =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (SSet.const (unitHomEquiv ((ihom Z.obj).obj X.obj) (eHomEquiv SSet k.hom)))
        (MonoidalClosed.curry H.h)) := by
    rw [Edge.tensor_edge, Edge.id_edge]
    apply Prod.ext
    · exact σ_zero_eq_yonedaEquiv_const _
    · exact edgeUnit_edge H
  -- The whiskered edge lives in the underlying internal hom.
  erw [Edge.map_edge, hw, ← SSet.yonedaEquiv_comp]

/-- Two 2-morphisms agree exactly when their base classes agree after identifying the endpoints
with the vertices of the internal hom given by the two maps. -/
private lemma eq_iff_of_base_eq {α β : f ⟶ g}
    {a b : HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm g.hom)}
    (hα : α.base = eqToHom (homEquiv_eq_mk f) ≫ a ≫ eqToHom (homEquiv_eq_mk g).symm)
    (hβ : β.base = eqToHom (homEquiv_eq_mk f) ≫ b ≫ eqToHom (homEquiv_eq_mk g).symm) :
    α = β ↔ a = b := by
  constructor
  · intro h
    -- The hom category of the bicategory is by definition the enriched hom category, and the two
    -- sides are by definition the conjugates of `a` and `b` by the identifications of endpoints.
    exact ((eqToIso (homEquiv_eq_mk f)).symm.homCongr (eqToIso (homEquiv_eq_mk g)).symm).injective
      (hα.symm.trans ((congrArg CatEnrichedOrdinary.Hom.base h).trans hβ))
  · rintro rfl
    exact CatEnrichedOrdinary.Hom.ext _ _ (hα.trans hβ.symm)

/-- Two homotopies represent the same 2-morphism exactly when their edge classes agree. -/
lemma homotopyClass₂_eq_iff (H J : Homotopy f.hom g.hom) :
    homotopyClass₂ H = homotopyClass₂ J ↔
      HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm J) :=
  eq_iff_of_base_eq (homotopyClass₂_base H) (homotopyClass₂_base J)

/-- Vertical composition of 2-morphisms is composition of the represented edge classes. -/
lemma homotopyClass₂_comp_eq_iff (H : Homotopy f.hom g.hom)
    (J : Homotopy g.hom h.hom) (N : Homotopy f.hom h.hom) :
    homotopyClass₂ H ≫ homotopyClass₂ J = homotopyClass₂ N ↔
      HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
        HomotopyCategory.homMk ((ihomEdgeEquiv g.hom h.hom).symm J) =
          HomotopyCategory.homMk ((ihomEdgeEquiv f.hom h.hom).symm N) := by
  have hb : (homotopyClass₂ H ≫ homotopyClass₂ J).base =
      eqToHom (homEquiv_eq_mk f) ≫
        (HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
          HomotopyCategory.homMk ((ihomEdgeEquiv g.hom h.hom).symm J)) ≫
        eqToHom (homEquiv_eq_mk h).symm := by
    -- Vertical composition uses the definitionally equal enriched hom category.
    erw [CatEnrichedOrdinary.Hom.base_comp, homotopyClass₂_base, homotopyClass₂_base]
    -- The conjugations by the endpoint identifications are by definition those of `Iso.homCongr`.
    exact (Iso.homCongr_comp (eqToIso (homEquiv_eq_mk f)).symm
      (eqToIso (homEquiv_eq_mk g)).symm (eqToIso (homEquiv_eq_mk h)).symm _ _).symm
  exact eq_iff_of_base_eq hb (homotopyClass₂_base N)

/-- A constant homotopy represents the identity 2-morphism. -/
lemma homotopyClass₂_eq_id (H : Homotopy f.hom f.hom)
    (hH : H.h = CartesianMonoidalCategory.fst X.obj Δ[1] ≫ f.hom) : homotopyClass₂ H = 𝟙 f := by
  have he : (ihomEdgeEquiv f.hom f.hom).symm H = Edge.id _ := by
    ext
    rw [ihomEdgeEquiv_symm_apply_edge, hH, Edge.id_edge, σ_zero_ihomObj₀Equiv_symm]
  apply CatEnrichedOrdinary.Hom.ext
  -- The identity in the bicategory is the identity in the enriched hom category.
  erw [homotopyClass₂_base, he, HomotopyCategory.homMk_id, CatEnrichedOrdinary.Hom.base_id]
  -- Evaluate the conjugation in the homotopy category of the internal hom.
  exact (congrArg (eqToHom (homEquiv_eq_mk f) ≫ ·) (Category.id_comp _)).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- The homotopy given by a degenerate edge of the internal hom represents the identity
2-morphism. -/
@[simp]
lemma homotopyClass₂_id :
    homotopyClass₂ (f := f) (g := f) (ihomEdgeEquiv f.hom f.hom (Edge.id _)) = 𝟙 f :=
  homotopyClass₂_eq_id _ (ihomEdgeEquiv_id_h f.hom)

/-- Composing with the class of a constant homotopy `J` does not change the class of `H`. The two
ends `g` and `h` of `J` are only propositionally equal, so the statement compares underlying
maps. -/
lemma homotopyClass₂_comp_eq_of_h_eq (H : Homotopy f.hom g.hom)
    (J : Homotopy g.hom h.hom) (hJ : J.h = CartesianMonoidalCategory.fst _ _ ≫ h.hom)
    (K : Homotopy f.hom h.hom) (hK : H.h = K.h) :
    homotopyClass₂ H ≫ homotopyClass₂ J = homotopyClass₂ K := by
  have hg : g = h := by
    ext1
    rw [← H.h₁, hK, K.h₁]
  subst hg
  obtain rfl : H = K := RelativeMorphism.Homotopy.ext hK
  rw [homotopyClass₂_eq_id J hJ, Category.comp_id]

/-- A vertical composite of represented 2-morphisms is the identity exactly when the
composite of the corresponding edge classes is the identity. -/
lemma homotopyClass₂_comp_eq_id_iff (H : Homotopy f.hom g.hom) (J : Homotopy g.hom f.hom) :
    homotopyClass₂ H ≫ homotopyClass₂ J = 𝟙 f ↔
      HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
        HomotopyCategory.homMk ((ihomEdgeEquiv g.hom f.hom).symm J) = 𝟙 _ := by
  simpa only [homotopyClass₂_id, Equiv.symm_apply_apply, HomotopyCategory.homMk_id] using
    homotopyClass₂_comp_eq_iff H J (ihomEdgeEquiv f.hom f.hom (Edge.id _))

end Homotopy

end SSet
