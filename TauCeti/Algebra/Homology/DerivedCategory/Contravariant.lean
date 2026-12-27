/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.Opposite
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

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

* `CategoryTheory.Functor.mapDerivedCategoryLeftOp`: the induced contravariant functor. On complexes
  it is described by `CategoryTheory.Functor.mapDerivedCategoryLeftOpFactors`.
* `CategoryTheory.Functor.mapDerivedCategoryLeftOpCompHomologyFunctorIso`: its homology in degree
  `n` is `F` applied to the homology in degree `-n`. On complexes it is computed by
  `CategoryTheory.Functor.mapDerivedCategoryLeftOpCompHomologyFunctorIso_hom_app_op_Q_obj`.
* `CategoryTheory.Functor.mapDerivedCategoryLeftOpSingleIso`: its value on single complexes,
  naturally in the object. It is computed by
  `CategoryTheory.Functor.mapDerivedCategoryLeftOpSingleIso_hom_app`.
* `CategoryTheory.Functor.mapDerivedCategoryLeftOpRightOpIso`: the comparison with the covariant
  functor `F.mapDerivedCategory` into the derived category of `Dᵒᵖ`.
* `CategoryTheory.Adjunction.mapDerivedCategoryLeftOp`: the adjunction on the right.

## Main results

* `CategoryTheory.Adjunction.mapDerivedCategoryLeftOp_unit_app_Q_obj`: at a complex, the unit is the
  unit of `F ⊣ G.leftOp` in each degree.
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

/-- The contravariant functor induced by `F` sends an object placed in degree `n` to its image
under `F` placed in degree `-n`, naturally in the object. -/
noncomputable def mapDerivedCategoryLeftOpSingleIso (n : ℤ) :
    (singleFunctor C n).op ⋙ F.mapDerivedCategoryLeftOp ≅ F.leftOp ⋙ singleFunctor D (-n) :=
  NatIso.ofComponents
    (fun X ↦ F.mapDerivedCategoryLeftOpFactors.app
        (op ((HomologicalComplex.single C (.up ℤ) n).obj X.unop)) ≪≫
      Q.mapIso ((F.leftOp.mapHomologicalComplex (.up ℤ)).mapIso
          (CochainComplex.opEquivalenceSingleIso n X.unop) ≪≫
        (HomologicalComplex.singleMapHomologicalComplex F.leftOp (.up ℤ) (-n)).app X))
    (fun {X Y} f ↦ by
      have h₁ := F.mapDerivedCategoryLeftOpFactors.hom.naturality
        ((HomologicalComplex.single C (.up ℤ) n).map f.unop).op
      have h₂ := congr(Q.map ((F.leftOp.mapHomologicalComplex (.up ℤ)).map
        $(CochainComplex.opEquivalenceSingleIso_hom_naturality n f.unop)))
      have h₃ := congr(Q.map $((HomologicalComplex.singleMapHomologicalComplex F.leftOp (.up ℤ)
        (-n)).hom.naturality f))
      simp only [map_comp] at h₂ h₃
      simp at h₁ h₂ h₃
      simp [reassoc_of% h₁, reassoc_of% h₂, h₃])

/-- `mapDerivedCategoryLeftOpSingleIso` is induced by an isomorphism of complexes: reverse the
degrees of the single complex (`CochainComplex.opEquivalenceSingleIso`), then apply `F` to its only
nonzero term. -/
@[reassoc]
lemma mapDerivedCategoryLeftOpSingleIso_hom_app (n : ℤ) (X : Cᵒᵖ) :
    (F.mapDerivedCategoryLeftOpSingleIso n).hom.app X =
      F.mapDerivedCategoryLeftOpFactors.hom.app
          (op ((HomologicalComplex.single C (.up ℤ) n).obj X.unop)) ≫
        Q.map ((F.leftOp.mapHomologicalComplex (.up ℤ)).map
            (CochainComplex.opEquivalenceSingleIso n X.unop).hom ≫
          (HomologicalComplex.singleMapHomologicalComplex F.leftOp (.up ℤ) (-n)).hom.app X) :=
  (rfl)

/-- The components of `mapDerivedCategoryLeftOpFactors`, from its definition. -/
private lemma mapDerivedCategoryLeftOpFactors_hom_app (K : (CochainComplex C ℤ)ᵒᵖ) :
    F.mapDerivedCategoryLeftOpFactors.hom.app K =
      F.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso C).hom.app K) ≫
        F.leftOp.mapDerivedCategoryFactors.hom.app
          ((CochainComplex.opEquivalence C).functor.obj K) := by
  have h : 𝟙 _ ≫ F.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso C).hom.app K) ≫ 𝟙 _ ≫
      F.leftOp.mapDerivedCategoryFactors.hom.app
        ((CochainComplex.opEquivalence C).functor.obj K) ≫ 𝟙 _ =
      F.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso C).hom.app K) ≫
        F.leftOp.mapDerivedCategoryFactors.hom.app
          ((CochainComplex.opEquivalence C).functor.obj K) := by
    simp only [Category.id_comp, Category.comp_id]
  -- `h` has the factors of the definition of `mapDerivedCategoryLeftOpFactors`; its associators
  -- are identities.
  exact h

/-- The components of the inverse of `mapDerivedCategoryLeftOpFactors`, from its definition. -/
private lemma mapDerivedCategoryLeftOpFactors_inv_app (K : (CochainComplex C ℤ)ᵒᵖ) :
    F.mapDerivedCategoryLeftOpFactors.inv.app K =
      F.leftOp.mapDerivedCategoryFactors.inv.app
          ((CochainComplex.opEquivalence C).functor.obj K) ≫
        F.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso C).inv.app K) := by
  have h : (((𝟙 _ ≫ F.leftOp.mapDerivedCategoryFactors.inv.app
      ((CochainComplex.opEquivalence C).functor.obj K)) ≫ 𝟙 _) ≫
        F.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso C).inv.app K)) ≫ 𝟙 _ =
      F.leftOp.mapDerivedCategoryFactors.inv.app
          ((CochainComplex.opEquivalence C).functor.obj K) ≫
        F.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso C).inv.app K) := by
    simp only [Category.id_comp, Category.comp_id]
  -- As in `mapDerivedCategoryLeftOpFactors_hom_app`, the identities are the associators.
  exact h

/-- The components of `mapDerivedCategoryLeftOpCompHomologyFunctorIso`, from its definition. -/
private lemma mapDerivedCategoryLeftOpCompHomologyFunctorIso_hom_app (n : ℤ)
    (X : (DerivedCategory C)ᵒᵖ) :
    (F.mapDerivedCategoryLeftOpCompHomologyFunctorIso n).hom.app X =
      (F.leftOp.mapDerivedCategoryCompHomologyFunctorIso n).hom.app
          ((opEquivalence C).functor.obj X) ≫
        F.leftOp.map ((opEquivalenceCompHomologyFunctorIso C n).hom.app X) := by
  have h : 𝟙 _ ≫ (F.leftOp.mapDerivedCategoryCompHomologyFunctorIso n).hom.app
      ((opEquivalence C).functor.obj X) ≫ 𝟙 _ ≫
        F.leftOp.map ((opEquivalenceCompHomologyFunctorIso C n).hom.app X) =
      (F.leftOp.mapDerivedCategoryCompHomologyFunctorIso n).hom.app
          ((opEquivalence C).functor.obj X) ≫
        F.leftOp.map ((opEquivalenceCompHomologyFunctorIso C n).hom.app X) := by
    simp only [Category.id_comp]
  -- As in `mapDerivedCategoryLeftOpFactors_hom_app`, the identities are the associators.
  exact h

/-- On a complex, `mapDerivedCategoryLeftOpCompHomologyFunctorIso` is the comparison
`CategoryTheory.ShortComplex.mapHomologyIso` for the opposite complex, followed by `F` applied to
`CochainComplex.opEquivalenceCompHomologyFunctorIso`, up to the identifications of homology in the
derived category with homology of complexes. -/
@[simp]
lemma mapDerivedCategoryLeftOpCompHomologyFunctorIso_hom_app_op_Q_obj (n : ℤ)
    (K : CochainComplex C ℤ) :
    (F.mapDerivedCategoryLeftOpCompHomologyFunctorIso n).hom.app (op (Q.obj K)) =
      (homologyFunctor D n).map (F.mapDerivedCategoryLeftOpFactors.hom.app (op K)) ≫
        (homologyFunctorFactors D n).hom.app _ ≫
          ((((CochainComplex.opEquivalence C).functor.obj (op K)).sc n).mapHomologyIso
            F.leftOp).hom ≫
            F.leftOp.map ((CochainComplex.opEquivalenceCompHomologyFunctorIso C n).hom.app (op K) ≫
              ((homologyFunctorFactors C (-n)).hom.app K).op) := by
  have h : (F.leftOp.mapDerivedCategoryCompHomologyFunctorIso n).hom.app
        ((opEquivalence C).functor.obj (op (Q.obj K))) ≫
      F.leftOp.map ((opEquivalenceCompHomologyFunctorIso C n).hom.app (op (Q.obj K))) =
      (homologyFunctor D n).map
          (F.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso C).hom.app (op K)) ≫
            F.leftOp.mapDerivedCategoryFactors.hom.app
              ((CochainComplex.opEquivalence C).functor.obj (op K))) ≫
        (homologyFunctorFactors D n).hom.app _ ≫
          ((((CochainComplex.opEquivalence C).functor.obj (op K)).sc n).mapHomologyIso
            F.leftOp).hom ≫
            F.leftOp.map ((CochainComplex.opEquivalenceCompHomologyFunctorIso C n).hom.app (op K) ≫
              ((homologyFunctorFactors C (-n)).hom.app K).op) := by
    have hnat := (F.leftOp.mapDerivedCategoryCompHomologyFunctorIso n).hom.naturality
      ((opEquivalenceCompQIso C).hom.app (op K))
    have hQ := F.leftOp.mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj n
      ((CochainComplex.opEquivalence C).functor.obj (op K))
    rw [opEquivalenceCompHomologyFunctorIso_hom_app_op_Q_obj]
    dsimp only [comp_obj, comp_map, op_obj, unop_op] at hnat hQ ⊢
    simp only [map_comp, Category.assoc]
    rw [← reassoc_of% hnat, hQ]
    simp only [Category.assoc, Iso.inv_hom_id_app_map_assoc]
  rw [mapDerivedCategoryLeftOpCompHomologyFunctorIso_hom_app,
    mapDerivedCategoryLeftOpFactors_hom_app]
  -- The two sides differ from those of `h` only by unfolding `mapDerivedCategoryLeftOp` in the
  -- types.
  exact h

variable [HasDerivedCategory.{w₄} Dᵒᵖ]

/-- Under the equivalence between the opposite of the derived category of `D` and the derived
category of `Dᵒᵖ`, the contravariant functor induced by `F : C ⥤ Dᵒᵖ` is the covariant functor
`F.mapDerivedCategory`. -/
noncomputable def mapDerivedCategoryLeftOpRightOpIso :
    F.mapDerivedCategoryLeftOp.rightOp ⋙ (opEquivalence D).functor ≅ F.mapDerivedCategory :=
  let h : Q ⋙ F.mapDerivedCategoryLeftOp.rightOp ≅ ((CochainComplex.opEquivalence C).functor ⋙
        F.leftOp.mapHomologicalComplex (.up ℤ)).rightOp ⋙ Q.op :=
    NatIso.ofComponents (fun K ↦ (F.mapDerivedCategoryLeftOpFactors.app (op K)).symm.op)
      (fun f ↦ Quiver.Hom.unop_inj (F.mapDerivedCategoryLeftOpFactors.inv.naturality f.op).symm)
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C (.up ℤ))
    (Q ⋙ F.mapDerivedCategoryLeftOp.rightOp ⋙ (opEquivalence D).functor)
    (Q ⋙ F.mapDerivedCategory) _ _
    -- The associators are omitted: they are identities, so the factors compose definitionally.
    (isoWhiskerRight h (opEquivalence D).functor ≪≫
      isoWhiskerLeft ((CochainComplex.opEquivalence C).functor ⋙
        F.leftOp.mapHomologicalComplex (.up ℤ)).rightOp (opEquivalenceCompQIso D) ≪≫
      isoWhiskerRight F.mapCochainComplexLeftOpRightOpIso Q ≪≫
      F.mapDerivedCategoryFactors.symm)

/-- On a complex, `mapDerivedCategoryLeftOpRightOpIso` is
`CategoryTheory.Functor.mapCochainComplexLeftOpRightOpIso`, up to the comparisons of the derived
functors with the functors on complexes. -/
@[simp]
lemma mapDerivedCategoryLeftOpRightOpIso_hom_app_Q_obj (K : CochainComplex C ℤ) :
    F.mapDerivedCategoryLeftOpRightOpIso.hom.app (Q.obj K) =
      (opEquivalence D).functor.map (F.mapDerivedCategoryLeftOpFactors.inv.app (op K)).op ≫
        (opEquivalenceCompQIso D).hom.app (op ((F.leftOp.mapHomologicalComplex (.up ℤ)).obj
          ((CochainComplex.opEquivalence C).functor.obj (op K)))) ≫
          Q.map (F.mapCochainComplexLeftOpRightOpIso.hom.app K) ≫
            F.mapDerivedCategoryFactors.inv.app K := by
  simp [mapDerivedCategoryLeftOpRightOpIso]

/-- On a complex, the inverse of `mapDerivedCategoryLeftOpRightOpIso` is that of
`CategoryTheory.Functor.mapCochainComplexLeftOpRightOpIso`, up to the comparisons of the derived
functors with the functors on complexes. -/
@[simp]
lemma mapDerivedCategoryLeftOpRightOpIso_inv_app_Q_obj (K : CochainComplex C ℤ) :
    F.mapDerivedCategoryLeftOpRightOpIso.inv.app (Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        Q.map (F.mapCochainComplexLeftOpRightOpIso.inv.app K) ≫
          (opEquivalenceCompQIso D).inv.app (op ((F.leftOp.mapHomologicalComplex (.up ℤ)).obj
            ((CochainComplex.opEquivalence C).functor.obj (op K)))) ≫
            (opEquivalence D).functor.map
              (F.mapDerivedCategoryLeftOpFactors.hom.app (op K)).op := by
  simp [mapDerivedCategoryLeftOpRightOpIso]

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable [HasDerivedCategory.{w₄} Dᵒᵖ] {F : C ⥤ Dᵒᵖ} {G : D ⥤ Cᵒᵖ}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G.leftOp)

/-- **Exact contravariant functors that are adjoint on the right induce contravariant functors of
derived categories that are adjoint on the right**: a bijection `Hom(Y, F X) ≃ Hom(X, G Y)`, natural
in `X` and `Y`, extends to all complexes `X` and `Y`. -/
noncomputable def mapDerivedCategoryLeftOp :
    F.mapDerivedCategoryLeftOp.rightOp ⊣ G.mapDerivedCategoryLeftOp :=
  adj.mapDerivedCategory.restrictFullyFaithful (Functor.FullyFaithful.id _)
    (opEquivalence D).fullyFaithfulFunctor
    (Functor.leftUnitor _ ≪≫ F.mapDerivedCategoryLeftOpRightOpIso.symm)
    (Functor.rightUnitor _).symm

/-- The unit of the adjunction on derived categories, from its definition. -/
private lemma mapDerivedCategoryLeftOp_unit_app (K : DerivedCategory C) :
    adj.mapDerivedCategoryLeftOp.unit.app K =
      adj.mapDerivedCategory.unit.app K ≫
        G.leftOp.mapDerivedCategory.map (F.mapDerivedCategoryLeftOpRightOpIso.inv.app K) := by
  have h : adj.mapDerivedCategory.unit.app K ≫
      G.leftOp.mapDerivedCategory.map
        (𝟙 _ ≫ F.mapDerivedCategoryLeftOpRightOpIso.inv.app K) ≫ 𝟙 _ =
      adj.mapDerivedCategory.unit.app K ≫
        G.leftOp.mapDerivedCategory.map (F.mapDerivedCategoryLeftOpRightOpIso.inv.app K) := by
    simp only [Category.id_comp, Category.comp_id]
  -- The identities in `h` are the components of the unitors in the definition of the adjunction.
  exact (adj.mapDerivedCategory.map_restrictFullyFaithful_unit_app (Functor.FullyFaithful.id _)
    (opEquivalence D).fullyFaithfulFunctor
    (Functor.leftUnitor _ ≪≫ F.mapDerivedCategoryLeftOpRightOpIso.symm)
    (Functor.rightUnitor _).symm K).trans h

/-- **The unit on complexes.** At a complex `K`, the unit of the adjunction on derived categories is
the unit of `F ⊣ G.leftOp` in each degree, up to the identification of the terms in degrees `n` and
`- -n` (`CategoryTheory.Functor.mapCochainComplexLeftOpRightOpIso`) and the comparisons
`CategoryTheory.Functor.mapDerivedCategoryLeftOpFactors` for `F` and `G`. -/
lemma mapDerivedCategoryLeftOp_unit_app_Q_obj (K : CochainComplex C ℤ) :
    adj.mapDerivedCategoryLeftOp.unit.app (Q.obj K) =
      Q.map ((adj.mapHomologicalComplex (.up ℤ)).unit.app K ≫
          (G.leftOp.mapHomologicalComplex (.up ℤ)).map
            (F.mapCochainComplexLeftOpRightOpIso.inv.app K)) ≫
        G.mapDerivedCategoryLeftOpFactors.inv.app (op ((F.leftOp.mapHomologicalComplex (.up ℤ)).obj
          ((CochainComplex.opEquivalence C).functor.obj (op K)))) ≫
          G.mapDerivedCategoryLeftOp.map (F.mapDerivedCategoryLeftOpFactors.hom.app (op K)).op := by
  have h : adj.mapDerivedCategory.unit.app (Q.obj K) ≫
      G.leftOp.mapDerivedCategory.map
        (F.mapDerivedCategoryLeftOpRightOpIso.inv.app (Q.obj K)) =
      Q.map ((adj.mapHomologicalComplex (.up ℤ)).unit.app K ≫
          (G.leftOp.mapHomologicalComplex (.up ℤ)).map
            (F.mapCochainComplexLeftOpRightOpIso.inv.app K)) ≫
        (G.leftOp.mapDerivedCategoryFactors.inv.app
            ((CochainComplex.opEquivalence D).functor.obj
              (op ((F.leftOp.mapHomologicalComplex (.up ℤ)).obj
                ((CochainComplex.opEquivalence C).functor.obj (op K))))) ≫
          G.leftOp.mapDerivedCategory.map ((opEquivalenceCompQIso D).inv.app
            (op ((F.leftOp.mapHomologicalComplex (.up ℤ)).obj
              ((CochainComplex.opEquivalence C).functor.obj (op K)))))) ≫
          G.leftOp.mapDerivedCategory.map ((opEquivalence D).functor.map
            (F.mapDerivedCategoryLeftOpFactors.hom.app (op K)).op) := by
    have hnat := G.leftOp.mapDerivedCategoryFactors.inv.naturality
      (F.mapCochainComplexLeftOpRightOpIso.inv.app K)
    rw [mapDerivedCategory_unit_app_Q_obj,
      Functor.mapDerivedCategoryLeftOpRightOpIso_inv_app_Q_obj]
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.rightOp_obj] at hnat ⊢
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_map_assoc]
    rw [reassoc_of% hnat]
  rw [mapDerivedCategoryLeftOp_unit_app, Functor.mapDerivedCategoryLeftOpFactors_inv_app]
  -- The two sides differ from those of `h` only by unfolding `G.mapDerivedCategoryLeftOp`.
  exact h

/-- The unit of the adjunction on derived categories is an isomorphism at `K` exactly when the unit
of `F ⊣ G.leftOp` is an isomorphism at every homology object of `K`. -/
lemma isIso_mapDerivedCategoryLeftOp_unit_app_iff (K : DerivedCategory C) :
    IsIso (adj.mapDerivedCategoryLeftOp.unit.app K) ↔
      ∀ n : ℤ, IsIso (adj.unit.app ((homologyFunctor C n).obj K)) := by
  have h : IsIso (adj.mapDerivedCategory.unit.app K ≫
      G.leftOp.mapDerivedCategory.map (F.mapDerivedCategoryLeftOpRightOpIso.inv.app K)) ↔
      ∀ n : ℤ, IsIso (adj.unit.app ((homologyFunctor C n).obj K)) := by
    rw [isIso_comp_right_iff]
    exact adj.isIso_mapDerivedCategory_unit_app_iff K
  rw [mapDerivedCategoryLeftOp_unit_app]
  -- The goal differs from `h` only by unfolding `G.mapDerivedCategoryLeftOp`.
  exact h

end CategoryTheory.Adjunction
