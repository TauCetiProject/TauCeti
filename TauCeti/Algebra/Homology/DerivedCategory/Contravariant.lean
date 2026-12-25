/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.Opposite
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Exact contravariant functors on derived categories

A contravariant functor between abelian categories is given here as a functor `F : C ⥤ Dᵒᵖ`. If it
is exact, it induces a contravariant functor of unbounded derived categories
`F.mapDerivedCategoryLeftOp : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory D`: apply `F` to each term of
a complex and reverse the degrees.

Two exact contravariant functors `F : C ⥤ Dᵒᵖ` and `G : D ⥤ Cᵒᵖ` can be adjoint on the right, that
is `F ⊣ G.leftOp`, or `Hom(Y, F X) ≃ Hom(X, G Y)`. Then the induced functors of derived categories
are adjoint on the right too. A duality is the case `F = G`, and the unit is the biduality map.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryLeftOp`: the induced contravariant functor.
* `CategoryTheory.Functor.mapDerivedCategoryLeftOpCompHomologyFunctorIso`: its homology in degree
  `n` is `F` applied to the homology in degree `-n`.
* `CategoryTheory.Functor.mapDerivedCategoryLeftOpSingleIso`: its value on a single complex.
* `CategoryTheory.Adjunction.mapDerivedCategoryLeftOp`: the adjunction on the right.

## Main results

* `CategoryTheory.Adjunction.isIso_mapDerivedCategoryLeftOp_unit_app_iff`: the unit is an
  isomorphism at a complex exactly when the unit of `F ⊣ G.leftOp` is one at all its homology
  objects.

## References

* M. Kashiwara, P. Schapira, *Categories and Sheaves*, Chapter 13.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory

universe w₁ w₂ w₃ w₄

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [HasDerivedCategory.{w₂} Cᵒᵖ]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₃} D]

attribute [local instance] preservesFiniteLimits_leftOp preservesFiniteColimits_leftOp

namespace CategoryTheory.Functor

variable (F : C ⥤ Dᵒᵖ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The contravariant functor of derived categories induced by an exact contravariant functor**
`F : C ⥤ Dᵒᵖ`. It applies `F` to each term of a complex and reverses the degrees. -/
noncomputable def mapDerivedCategoryLeftOp : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory D :=
  (opEquivalence C).functor ⋙ F.leftOp.mapDerivedCategory

/-- On complexes, `F.mapDerivedCategoryLeftOp` reverses the complex and applies `F` to each term. -/
noncomputable def mapDerivedCategoryLeftOpFactors :
    Q.op ⋙ F.mapDerivedCategoryLeftOp ≅
      ((CochainComplex.opEquivalence C).functor ⋙ F.leftOp.mapHomologicalComplex (.up ℤ)) ⋙ Q :=
  (associator _ _ _).symm ≪≫ isoWhiskerRight (opEquivalenceCompQIso C) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ F.leftOp.mapDerivedCategoryFactors ≪≫
    (associator _ _ _).symm

/-- The homology in degree `n` of the image of `K` under the contravariant functor induced by `F` is
`F` applied to the homology of `K` in degree `-n`. -/
noncomputable def mapDerivedCategoryLeftOpCompHomologyFunctorIso (n : ℤ) :
    F.mapDerivedCategoryLeftOp ⋙ homologyFunctor D n ≅
      (homologyFunctor C (-n)).op ⋙ F.leftOp :=
  associator _ _ _ ≪≫
    isoWhiskerLeft _ (F.leftOp.mapDerivedCategoryCompHomologyFunctorIso n) ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerRight (opEquivalenceCompHomologyFunctorIso C n) _

/-- The contravariant functor induced by `F` sends the object `X` placed in degree `n` to its image
under `F` placed in degree `-n`. -/
noncomputable def mapDerivedCategoryLeftOpSingleIso (n : ℤ) (X : C) :
    F.mapDerivedCategoryLeftOp.obj (op ((singleFunctor C n).obj X)) ≅
      (singleFunctor D (-n)).obj (F.obj X).unop :=
  F.leftOp.mapDerivedCategory.mapIso (opEquivalenceSingleIso C n X) ≪≫
    (F.leftOp.mapDerivedCategorySingleFunctor (-n)).app (op X)

variable [HasDerivedCategory.{w₄} Dᵒᵖ]

/-- Under the equivalence between the opposite of the derived category of `D` and the derived
category of `Dᵒᵖ`, the contravariant functor induced by `F : C ⥤ Dᵒᵖ` is the covariant functor
`F.mapDerivedCategory`. -/
noncomputable def mapDerivedCategoryLeftOpRightOpIso :
    F.mapDerivedCategoryLeftOp.rightOp ⋙ (opEquivalence D).functor ≅ F.mapDerivedCategory :=
  -- The degrees are reversed twice, so the terms of the two complexes agree up to `- -n = n`.
  let e : ((CochainComplex.opEquivalence C).functor ⋙
        F.leftOp.mapHomologicalComplex (.up ℤ)).rightOp ⋙
        (CochainComplex.opEquivalence D).functor ≅ F.mapHomologicalComplex (.up ℤ) :=
    NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ F.mapIso (K.XIsoOfEq (neg_neg n)))
      (fun i j _ ↦ by
        simp [CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence,
          ← Functor.map_comp]))
      (fun f ↦ by
        ext n
        simp [CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence,
          ← Functor.map_comp, HomologicalComplex.XIsoOfEq_hom_naturality])
  let h : Q ⋙ F.mapDerivedCategoryLeftOp.rightOp ≅ ((CochainComplex.opEquivalence C).functor ⋙
        F.leftOp.mapHomologicalComplex (.up ℤ)).rightOp ⋙ Q.op :=
    NatIso.ofComponents (fun K ↦ (F.mapDerivedCategoryLeftOpFactors.app (op K)).symm.op)
      (fun f ↦ Quiver.Hom.unop_inj (F.mapDerivedCategoryLeftOpFactors.inv.naturality f.op).symm)
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C (.up ℤ))
    (Q ⋙ F.mapDerivedCategoryLeftOp.rightOp ⋙ (opEquivalence D).functor)
    (Q ⋙ F.mapDerivedCategory) _ _
    (isoWhiskerRight h (opEquivalence D).functor ≪≫
      isoWhiskerLeft ((CochainComplex.opEquivalence C).functor ⋙
        F.leftOp.mapHomologicalComplex (.up ℤ)).rightOp (opEquivalenceCompQIso D) ≪≫
      isoWhiskerRight e Q ≪≫ F.mapDerivedCategoryFactors.symm)

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

/-- Composing an adjunction with an equivalence, and replacing the left adjoint by an isomorphic
functor, does not change the objects at which the unit is an isomorphism. -/
private lemma isIso_comp_ofNatIsoLeft_unit_app_iff {A B E : Type*} [Category* A] [Category* B]
    [Category* E] {L : A ⥤ B} {R : B ⥤ A} (h : L ⊣ R) (e : B ≌ E) {L' : A ⥤ E}
    (i : L ⋙ e.functor ≅ L') (X : A) :
    IsIso (((h.comp e.toAdjunction).ofNatIsoLeft i).unit.app X) ↔ IsIso (h.unit.app X) := by
  simp only [ofNatIsoLeft, comp_unit_app, NatTrans.comp_app, Functor.whiskerRight_app]
  rw [isIso_comp_right_iff, isIso_comp_right_iff]

variable [HasDerivedCategory.{w₄} Dᵒᵖ] {F : C ⥤ Dᵒᵖ} {G : D ⥤ Cᵒᵖ}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G.leftOp)

/-- **Exact contravariant functors that are adjoint on the right induce contravariant functors of
derived categories that are adjoint on the right**: a bijection `Hom(Y, F X) ≃ Hom(X, G Y)`, natural
in `X` and `Y`, extends to all complexes `X` and `Y`. -/
noncomputable def mapDerivedCategoryLeftOp :
    F.mapDerivedCategoryLeftOp.rightOp ⊣ G.mapDerivedCategoryLeftOp :=
  (adj.mapDerivedCategory.comp (opEquivalence D).symm.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerRight F.mapDerivedCategoryLeftOpRightOpIso.symm (opEquivalence D).inverse ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (opEquivalence D).unitIso.symm ≪≫
      Functor.rightUnitor _)

/-- The unit of the adjunction on derived categories is an isomorphism at `K` exactly when the unit
of `F ⊣ G.leftOp` is an isomorphism at every homology object of `K`. -/
lemma isIso_mapDerivedCategoryLeftOp_unit_app_iff (K : DerivedCategory C) :
    IsIso (adj.mapDerivedCategoryLeftOp.unit.app K) ↔
      ∀ n : ℤ, IsIso (adj.unit.app ((homologyFunctor C n).obj K)) :=
  (isIso_comp_ofNatIsoLeft_unit_app_iff adj.mapDerivedCategory
    (opEquivalence D).symm _ K).trans
    (adj.isIso_mapDerivedCategory_unit_app_iff K)

end CategoryTheory.Adjunction
