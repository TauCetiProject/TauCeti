/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.HoFunctorIhom

/-!
# Precomposition and extensions of diagrams

Suppose each diagram on a simplicial set `A` with values in a quasicategory extends up to
equivalence along `f : A ⟶ B`. Suppose also that after any change of target, the chosen
extension is equivalent to every strict extension of the resulting diagram. Then precomposition
with `f` induces an equivalence of the homotopy categories of functor quasicategories.

To construct the inverse for a target `Q`, extend the universal diagram
`A ⟶ Fun(Fun(A, Q), Q)`, then exchange the arguments of the extension. Its comparison with
the universal diagram gives the counit. The unit follows by changing the target to
`Fun(Fun(B, Q), Q)`, where the universal diagram on `B` is a strict extension.
-/

open CategoryTheory MonoidalClosed

universe u

namespace SSet

variable {A B : SSet.{u}}

/-- Isomorphic diagrams with values in a functor simplicial set induce naturally isomorphic
functors on homotopy categories after exchanging the arguments. -/
private lemma nonempty_iso_mapHomotopyCategory_ihomSwapEquiv {Q : SSet.{u}}
    {g g' : B ⟶ (ihom A).obj Q}
    (h : Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g'))) :
    Nonempty (mapHomotopyCategory (ihomSwapEquiv A B Q g) ≅
      mapHomotopyCategory (ihomSwapEquiv A B Q g')) := by
  have h' := (HomotopyCategory.nonempty_iso_mk_ihomSwapEquiv_iff g g').2 h
  have := h'.map (ihomHoFunctor A ((ihom B).obj Q)).mapIso
  rwa [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm, ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm] at this

/-- If every diagram extends up to equivalence, and its extension after any postcomposition
agrees up to equivalence with any strict extension, then restriction induces an equivalence on
the homotopy categories of diagrams. Neither `A` nor `B` needs to be a quasicategory. -/
public theorem isEquivalence_hoFunctor_map_pre_of_exists_extension (f : A ⟶ B)
    (h : ∀ (T : SSet.{u}) [T.Quasicategory] (v : A ⟶ T), ∃ w : B ⟶ T,
      Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv A T).symm (f ≫ w)) ≅
        HomotopyCategory.mk ((ihomObj₀Equiv A T).symm v)) ∧
      ∀ (U : SSet.{u}) [U.Quasicategory] (t : T ⟶ U) (g : B ⟶ U), v ≫ t = f ≫ g →
        Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv B U).symm (w ≫ t)) ≅
          HomotopyCategory.mk ((ihomObj₀Equiv B U).symm g)))
    (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence := by
  let p := (pre f).app Q
  let ev (K : SSet.{u}) := ihomSwapEquiv K ((ihom K).obj Q) Q (𝟙 _)
  have hev (K : SSet.{u}) :
      ihomSwapEquiv _ _ _ (ev K) = 𝟙 ((ihom K).obj Q) := by
    rw [← ihomSwapEquiv_symm]
    exact Equiv.symm_apply_apply _ _
  obtain ⟨w, hw, hw'⟩ := h _ (ev A)
  have comm : ev A ≫ (pre p).app Q = f ≫ ev B := by
    apply (ihomSwapEquiv _ _ _).injective
    rw [ihomSwapEquiv_comp_pre_app, ihomSwapEquiv_comp, hev, hev,
      Category.id_comp, Category.comp_id]
  have hu := nonempty_iso_mapHomotopyCategory_ihomSwapEquiv (hw' _ _ _ comm)
  have hc := nonempty_iso_mapHomotopyCategory_ihomSwapEquiv hw
  rw [ihomSwapEquiv_comp_pre_app, hev, mapHomotopyCategory_comp, mapHomotopyCategory_id] at hu
  rw [ihomSwapEquiv_comp, hev, mapHomotopyCategory_comp, mapHomotopyCategory_id] at hc
  exact (CategoryTheory.Equivalence.mk (mapHomotopyCategory p)
    (mapHomotopyCategory (ihomSwapEquiv _ _ _ w)) hu.some.symm hc.some).isEquivalence_functor

/-- Precomposition along an isomorphism induces an equivalence on homotopy categories
of diagrams for any target. -/
public theorem isEquivalence_hoFunctor_map_pre_of_isIso (f : A ⟶ B) [IsIso f] (Q : SSet.{u}) :
    (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence := by
  have : IsIso ((pre f).app Q) :=
    inferInstanceAs (IsIso ((internalHom.map f.op).app Q))
  exact (Cat.equivOfIso (asIso (hoFunctor.map ((pre f).app Q)))).isEquivalence_functor

/-- Cancel the first leg of a composite when it induces an equivalence on
homotopy categories of diagrams in the chosen target. -/
public theorem isEquivalence_hoFunctor_map_pre_comp_iff {D : SSet.{u}}
    (f : A ⟶ B) (g : B ⟶ D) (Q : SSet.{u})
    (h : (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence) :
    (hoFunctor.map ((pre (f ≫ g)).app Q)).toFunctor.IsEquivalence ↔
      (hoFunctor.map ((pre g).app Q)).toFunctor.IsEquivalence := by
  rw [pre_map, NatTrans.comp_app, Functor.map_comp, Cat.Hom.comp_toFunctor]
  exact ⟨fun _ ↦ Functor.isEquivalence_of_comp_right _
    (hoFunctor.map ((pre f).app Q)).toFunctor, fun _ ↦ inferInstance⟩

end SSet
