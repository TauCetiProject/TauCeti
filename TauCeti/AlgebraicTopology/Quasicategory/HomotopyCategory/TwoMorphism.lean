/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Pseudofunctor

/-!
# Homotopies as 2-morphisms of quasicategories

A simplicial homotopy between two functors defines a 2-morphism in the bicategory of
quasicategories. Every 2-morphism is obtained in this way, and whiskering is induced by
precomposition and postcomposition of homotopies.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet.QCat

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

/-- The homotopy representing a 2-morphism, expressed at the vertices of the enriched hom. -/
private noncomputable def edgeUnit (H : Homotopy f.hom g.hom) :
    Edge (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))
      (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet g.hom)) :=
  ((ihomEdgeEquiv f.hom g.hom).symm H).ofEq
    (by rw [ihomObj₀Equiv_symm_eq_unitHomEquiv]; rfl)
    (by rw [ihomObj₀Equiv_symm_eq_unitHomEquiv]; rfl)

private lemma edgeUnit_edge (H : Homotopy f.hom g.hom) :
    (edgeUnit H).edge = SSet.yonedaEquiv (curry H.h) :=
  ihomEdgeEquiv_symm_apply_edge f.hom g.hom H

private lemma homotopyClass₂_base_unit (H : Homotopy f.hom g.hom) :
    (homotopyClass₂ H).base = eqToHom rfl ≫ HomotopyCategory.homMk (edgeUnit H) ≫ eqToHom rfl := by
  rw [homotopyClass₂_base]
  exact HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom _ _ (by rfl) _ _ _ _

/-- Right whiskering of a 2-morphism represented by a homotopy is postcomposition
of the homotopy. -/
lemma homotopyClass₂_postcomp (H : Homotopy f.hom g.hom) (k : Y ⟶ Z) :
    homotopyClass₂ (f := f ≫ k) (g := g ≫ k) (H.postcomp k.hom) =
      Bicategory.whiskerRight (homotopyClass₂ H) k := by
  apply CatEnrichedOrdinary.Hom.ext
  erw [homotopyClass₂_base_unit, whiskerRight_base_eq _ _ _ (homotopyClass₂_base_unit H)]
  apply HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom
  erw [edgeUnit_edge, Edge.map_edge, edgeUnit_edge, Homotopy.postcomp_h,
    ← SSet.yonedaEquiv_comp, ← curry_natural_right]

/-- Left whiskering of a 2-morphism represented by a homotopy is precomposition
of the homotopy. -/
lemma homotopyClass₂_precomp (H : Homotopy f.hom g.hom) (k : Z ⟶ X) :
    homotopyClass₂ (f := k ≫ f) (g := k ≫ g) (H.precomp k.hom) =
      Bicategory.whiskerLeft k (homotopyClass₂ H) := by
  apply CatEnrichedOrdinary.Hom.ext
  erw [homotopyClass₂_base_unit, whiskerLeft_base_eq _ _ _ (homotopyClass₂_base_unit H)]
  apply HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom
  erw [edgeUnit_edge, Homotopy.precomp_h, ← curry_pre_app]
  -- Precomposition is composition with the constant simplex at the precomposing functor.
  rw [SSet.yonedaEquiv_comp]
  have hw : (leftWhiskerEdge k (edgeUnit H)).edge =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (SSet.const (unitHomEquiv ((ihom Z.obj).obj X.obj) (eHomEquiv SSet k.hom)))
        (curry H.h)) := by
    erw [leftWhiskerEdge_edge]
    apply Prod.ext
    · exact σ_zero_eq_yonedaEquiv_const _
    · exact edgeUnit_edge H
  erw [Edge.map_edge, hw, ← SSet.yonedaEquiv_comp]

/-- The identity composition of two 2-morphisms represented by homotopies is the
identity composition of their edge classes in the homotopy category of the internal hom. -/
lemma homMk_comp_eq_id_of_homotopyClass₂_comp (H : Homotopy f.hom g.hom)
    (J : Homotopy g.hom f.hom) (h : homotopyClass₂ H ≫ homotopyClass₂ J = 𝟙 f) :
    HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv g.hom f.hom).symm J) = 𝟙 _ := by
  have hb := congrArg CatEnrichedOrdinary.Hom.base h
  erw [CatEnrichedOrdinary.Hom.base_comp, homotopyClass₂_base, homotopyClass₂_base,
    CatEnrichedOrdinary.Hom.base_id] at hb
  let a : ((ihom X.obj).obj Y.obj).HomotopyCategory := CatEnrichedOrdinary.homEquiv f
  have ha : a = HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) := homEquiv_eq_mk f
  apply (cancel_epi (eqToHom ha)).1
  apply (cancel_mono (eqToHom ha.symm)).1
  have hb' : (eqToHom ha ≫ HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
      eqToHom (homEquiv_eq_mk g).symm) ≫
      (eqToHom (homEquiv_eq_mk g) ≫ HomotopyCategory.homMk ((ihomEdgeEquiv g.hom f.hom).symm J) ≫
        eqToHom ha.symm) = 𝟙 a := hb
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hb'
  simp only [Category.assoc, Category.comp_id, eqToHom_trans, eqToHom_refl]
  exact hb'

end SSet.QCat
