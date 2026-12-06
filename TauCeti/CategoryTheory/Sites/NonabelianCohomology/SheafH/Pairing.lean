/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Product

/-!
# Products of torsors under abelian sheaves

The product torsor compares an equivariant pairing of two torsors with addition in cohomology.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable {F : Sheaf J AddCommGrpCat.{w}}

universe w'

/-- A pairing of torsors equivariant for multiplication of their acting group elements
represents the sum of their classes in first cohomology. -/
theorem NonabelianH1.equivSheafH_mk_add_of_pairing
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    (P Q R : Torsor ((abelianSheafToGrpSheaf J).obj F))
    (τ : FunctorToTypes.prod P.sheaf.obj Q.sheaf.obj ⟶ R.sheaf.obj)
    (hτ : ∀ (U : Cᵒᵖ) (a b : ((abelianSheafToGrpSheaf J).obj F).obj.obj U)
      (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
        τ.app U (a • p, b • q) = (a * b) • τ.app U (p, q)) :
    equivSheafH F (mk R) = equivSheafH F (mk P) + equivSheafH F (mk Q) := by
  let T := P.abelianProd Q
  let x := equivSheafH (F ⨯ F) (mk T)
  have hp : H.map (prod.fst : F ⨯ F ⟶ F) 1 x = equivSheafH F (mk P) := by
    rw [← equivSheafH_map]
    exact congrArg (equivSheafH F) (map_mk_eq_mk (P := T) (P.abelianProdFst Q) fun U a p ↦ by
      rw [Torsor.abelianProdFst_hom_app, Torsor.abelianProdSectionsEquiv_smul,
        Torsor.abelianProdFst_hom_app, pairGroupEquiv_fst])
  have hq : H.map (prod.snd : F ⨯ F ⟶ F) 1 x = equivSheafH F (mk Q) := by
    rw [← equivSheafH_map]
    exact congrArg (equivSheafH F) (map_mk_eq_mk (P := T) (P.abelianProdSnd Q) fun U a p ↦ by
      rw [Torsor.abelianProdSnd_hom_app, Torsor.abelianProdSectionsEquiv_smul,
        Torsor.abelianProdSnd_hom_app, pairGroupEquiv_snd])
  have hr : H.map ((prod.fst : F ⨯ F ⟶ F) + prod.snd) 1 x = equivSheafH F (mk R) := by
    rw [← equivSheafH_map]
    refine congrArg (equivSheafH F) (map_mk_eq_mk (P := T)
      (ObjectProperty.homMk (P.abelianProdToPair Q ≫ τ)) fun U a p ↦ ?_)
    dsimp only [T] at p
    simp only [ObjectProperty.homMk_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
    have happ (s : (P.abelianProd Q).sheaf.obj.obj U) :
        τ.app U ((P.abelianProdToPair Q).app U s) =
          τ.app U (P.abelianProdSectionsEquiv Q U s) :=
      congrArg (τ.app U) (P.abelianProdToPair_app Q U s)
    rw [happ, happ, Torsor.abelianProdSectionsEquiv_smul, pairGroupEquiv_add]
    exact hτ U _ _ _ _
  rw [← hr, H.map_add_apply, hp, hq]

end CategoryTheory.Sheaf
