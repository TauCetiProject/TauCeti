/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Pseudofunctor
import Mathlib.CategoryTheory.HomCongr

/-!
# Whiskering and composition of represented 2-morphisms of quasicategories

The 2-morphism `SSet.Homotopy.homotopyClass₂` represented by a simplicial homotopy, and the
fact that every 2-morphism is represented in this way, are in
`TauCeti/AlgebraicTopology/Quasicategory/HomotopyCategory/Pseudofunctor.lean`. This file
describes the operations of the bicategory of quasicategories on represented 2-morphisms.

## Main results

* `SSet.Homotopy.homotopyClass₂_postcomp`, `SSet.Homotopy.homotopyClass₂_precomp`: whiskering
  is given by postcomposition and precomposition of homotopies.
* `SSet.Homotopy.homotopyClass₂_eq_iff`: two homotopies represent the same 2-morphism exactly
  when their edges have the same class in the homotopy category of the functor quasicategory.
* `SSet.Homotopy.homotopyClass₂_comp_eq_iff`: vertical composition is composition of these
  edge classes.
* `SSet.Homotopy.homotopyClass₂_id`, `SSet.Homotopy.homotopyClass₂_comp_eq_id_iff`: the constant
  homotopy represents the identity, and the resulting criterion for a vertical composite to be
  the identity.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet.Homotopy

open QCat

variable {X Y Z : QCat.{u}} {f g h : X ⟶ Y}

/-- The vertex of the internal hom given by a map is its vertex in the enriched hom. -/
private lemma ihomObj₀Equiv_symm_hom_eq (f : X ⟶ Y) :
    (ihomObj₀Equiv X.obj Y.obj).symm f.hom =
      unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom) := by
  rw [ihomObj₀Equiv_symm_eq_unitHomEquiv]
  -- `eHomEquiv SSet` is by definition the currying `curry'` of the closed structure.
  rfl

/-- The homotopy representing a 2-morphism, expressed at the vertices of the enriched hom. -/
private noncomputable def edgeUnit (H : Homotopy f.hom g.hom) :
    Edge (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))
      (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet g.hom)) :=
  ((ihomEdgeEquiv f.hom g.hom).symm H).ofEq
    (ihomObj₀Equiv_symm_hom_eq f) (ihomObj₀Equiv_symm_hom_eq g)

private lemma edgeUnit_edge_eq (H : Homotopy f.hom g.hom) :
    (edgeUnit H).edge = ((ihomEdgeEquiv f.hom g.hom).symm H).edge :=
  Edge.ofEq_edge _ (ihomObj₀Equiv_symm_hom_eq f) (ihomObj₀Equiv_symm_hom_eq g)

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
  -- Normalize the curried edge in the underlying simplicial internal hom.
  erw [edgeUnit_edge, Edge.map_edge, edgeUnit_edge, Homotopy.postcomp_h,
    ← SSet.yonedaEquiv_comp, ← curry_natural_right]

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
  have hw : (leftWhiskerEdge k (edgeUnit H)).edge =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (SSet.const (unitHomEquiv ((ihom Z.obj).obj X.obj) (eHomEquiv SSet k.hom)))
        (MonoidalClosed.curry H.h)) := by
    -- The two hom-category instances give the same underlying simplex.
    erw [leftWhiskerEdge_edge]
    apply Prod.ext
    · exact σ_zero_eq_yonedaEquiv_const _
    · exact edgeUnit_edge H
  -- The whiskered edge lives in the underlying internal hom.
  erw [Edge.map_edge, hw, ← SSet.yonedaEquiv_comp]

/-- Two homotopies represent the same 2-morphism exactly when their edge classes agree. -/
lemma homotopyClass₂_eq_iff (H J : Homotopy f.hom g.hom) :
    homotopyClass₂ H = homotopyClass₂ J ↔
      HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) =
        HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm J) := by
  constructor
  · intro h
    have hb := congrArg CatEnrichedOrdinary.Hom.base h
    rw [homotopyClass₂_base, homotopyClass₂_base] at hb
    exact ((eqToIso (homEquiv_eq_mk f)).symm.homCongr
      (eqToIso (homEquiv_eq_mk g)).symm).injective hb
  · intro h
    apply CatEnrichedOrdinary.Hom.ext
    rw [homotopyClass₂_base, homotopyClass₂_base, h]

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
    exact (Iso.homCongr_comp (eqToIso (homEquiv_eq_mk f)).symm
      (eqToIso (homEquiv_eq_mk g)).symm (eqToIso (homEquiv_eq_mk h)).symm _ _).symm
  constructor
  · intro he
    have hc := congrArg CatEnrichedOrdinary.Hom.base he
    rw [hb, homotopyClass₂_base] at hc
    exact ((eqToIso (homEquiv_eq_mk f)).symm.homCongr
      (eqToIso (homEquiv_eq_mk h)).symm).injective hc
  · intro he
    apply CatEnrichedOrdinary.Hom.ext
    rw [hb, homotopyClass₂_base]
    exact congrArg ((eqToIso (homEquiv_eq_mk f)).symm.homCongr
      (eqToIso (homEquiv_eq_mk h)).symm) he

/-- The constant homotopy represents the identity 2-morphism. -/
@[simp]
lemma homotopyClass₂_id :
    homotopyClass₂ (f := f) (g := f) (ihomEdgeEquiv f.hom f.hom (Edge.id _)) = 𝟙 f := by
  apply CatEnrichedOrdinary.Hom.ext
  -- The identity in the bicategory is the identity in the enriched hom category.
  erw [homotopyClass₂_base, Equiv.symm_apply_apply, HomotopyCategory.homMk_id,
    CatEnrichedOrdinary.Hom.base_id]
  -- Evaluate the conjugation in the homotopy category of the internal hom.
  exact (congrArg (eqToHom (homEquiv_eq_mk f) ≫ ·) (Category.id_comp _)).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- A vertical composite of represented 2-morphisms is the identity exactly when the
composite of the corresponding edge classes is the identity. -/
lemma homotopyClass₂_comp_eq_id_iff (H : Homotopy f.hom g.hom) (J : Homotopy g.hom f.hom) :
    homotopyClass₂ H ≫ homotopyClass₂ J = 𝟙 f ↔
      HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
        HomotopyCategory.homMk ((ihomEdgeEquiv g.hom f.hom).symm J) = 𝟙 _ := by
  simpa only [homotopyClass₂_id, Equiv.symm_apply_apply, HomotopyCategory.homMk_id] using
    homotopyClass₂_comp_eq_iff H J (ihomEdgeEquiv f.hom f.hom (Edge.id _))

end SSet.Homotopy
