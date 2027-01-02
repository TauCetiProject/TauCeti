/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.HoFunctorIhom

/-!
# Precomposition along homotopic maps

Suppose a simplicial homotopy from `f` to `g` has components that become isomorphisms in
the homotopy category. For each quasicategory `Q`, precomposition with `f` and `g` then induces
naturally isomorphic functors on the homotopy categories of diagrams with values in `Q`.

This gives a criterion for a retraction to induce equivalences on such homotopy categories.
It suffices that the identity and the composite of the retraction with its section can be
reached from a common map by two homotopies with invertible components.
-/

open CategoryTheory MonoidalClosed Simplicial

universe u

namespace SSet

variable {A B : SSet.{u}}

/-- A homotopy constant at a vertex gives an isomorphism there in the homotopy category. -/
public lemma Homotopy.isIso_homMk_component_of_verticalEdge {f g : A ⟶ B}
    (H : Homotopy f g) (x : A _⦋0⦌) {y : B _⦋0⦌}
    (h : H.h.app _ (verticalEdge x) = B.σ 0 y) :
    IsIso (HomotopyCategory.homMk (H.component x)) := by
  refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq ?_).1
    (Edge.isEquivalence_id y).isIso_homotopyCategoryHomMk
  rw [Edge.id_edge, H.component_edge, yonedaEquiv_comp, yonedaEquiv_lift_const_id, h]

/-- A homotopy with components invertible in `ho B` induces a natural isomorphism between
precomposition functors `ho Fun(B, Q) ⥤ ho Fun(A, Q)`. The simplicial sets indexing the diagrams
can be arbitrary. -/
public lemma Homotopy.nonempty_iso_mapHomotopyCategory_pre_app {f g : A ⟶ B}
    (H : Homotopy f g) (hH : ∀ x : A _⦋0⦌, IsIso (HomotopyCategory.homMk (H.component x)))
    (Q : SSet.{u}) [Q.Quasicategory] :
    Nonempty (mapHomotopyCategory ((pre f).app Q) ≅ mapHomotopyCategory ((pre g).app Q)) := by
  -- The universal diagram carries the components of the homotopy to equivalences.
  let d := ihomSwapEquiv B ((ihom B).obj Q) Q (𝟙 _)
  have he : ((ihomEdgeEquiv _ _).symm (H.postcomp d)).IsEquivalence := by
    rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
    intro x
    have hx : ((H.postcomp d).component x).IsEquivalence := by
      rw [Homotopy.component_postcomp, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
        ← mapHomotopyCategory_map_homMk]
      have := hH x
      exact (mapHomotopyCategory d).map_isIso _
    rwa [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] at hx
  -- Exchanging the arguments of the universal diagram gives precomposition itself.
  have hs := (HomotopyCategory.nonempty_iso_mk_ihomSwapEquiv_iff (f ≫ d) (g ≫ d)).2
    (HomotopyCategory.nonempty_iso_mk_iff.2 ⟨_, he⟩)
  have hd : ihomSwapEquiv _ _ _ d = 𝟙 ((ihom B).obj Q) := by
    rw [← ihomSwapEquiv_symm]
    exact Equiv.symm_apply_apply _ _
  rw [ihomSwapEquiv_comp, ihomSwapEquiv_comp, hd, Category.id_comp, Category.id_comp] at hs
  have := hs.map (ihomHoFunctor _ _).mapIso
  rwa [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm, ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm] at this

/-- If the identity and the composite with a section admit homotopies from a common map whose
components are isomorphisms in the homotopy category, then precomposition with the retraction
induces an equivalence of homotopy categories of diagrams with values in any quasicategory. -/
public theorem isEquivalence_hoFunctor_map_pre_of_retraction (f : A ⟶ B) (s : B ⟶ A)
    (hs : s ≫ f = 𝟙 B) (g : A ⟶ A) (H : Homotopy g (𝟙 A)) (K : Homotopy g (f ≫ s))
    (hH : ∀ x : A _⦋0⦌, IsIso (HomotopyCategory.homMk (H.component x)))
    (hK : ∀ x : A _⦋0⦌, IsIso (HomotopyCategory.homMk (K.component x)))
    (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence := by
  obtain ⟨α⟩ := H.nonempty_iso_mapHomotopyCategory_pre_app hH Q
  obtain ⟨β⟩ := K.nonempty_iso_mapHomotopyCategory_pre_app hK Q
  rw [pre_id, NatTrans.id_app, mapHomotopyCategory_id] at α
  rw [pre_map, NatTrans.comp_app, mapHomotopyCategory_comp] at β
  refine (CategoryTheory.Equivalence.mk (mapHomotopyCategory ((pre f).app Q))
    (mapHomotopyCategory ((pre s).app Q)) (eqToIso ?_) (β.symm ≪≫ α)).isEquivalence_functor
  rw [← mapHomotopyCategory_comp, ← NatTrans.comp_app, ← pre_map, hs, pre_id, NatTrans.id_app,
    mapHomotopyCategory_id]

end SSet
