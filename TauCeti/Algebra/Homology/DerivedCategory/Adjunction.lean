/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic

/-!
# Adjunctions of exact functors on derived categories

Let `F : C ⥤ D` and `G : D ⥤ C` be exact functors between abelian categories. If `F` is left adjoint
to `G`, then `F.mapDerivedCategory` is left adjoint to `G.mapDerivedCategory`. No resolutions are
necessary, because both functors act on complexes degreewise.

If the identity functor of `C` is a retract of `F ⋙ G`, then `F.mapDerivedCategory` is faithful,
because the retraction induces one of derived functors. For an adjunction `F ⊣ G`, this is a natural
retraction of the unit. Faithfulness of `F` alone is not sufficient: the forgetful functor to vector
spaces from the representations of a finite group over a field, whose characteristic divides the
order of the group, sends all extension classes to zero, and some of these classes are nonzero.

Together the two statements show that an exact left adjoint `F` with these properties reflects
compactness for coproducts in derived categories
(`CategoryTheory.Adjunction.isCompactForCoproducts_of_mapDerivedCategory_obj`).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor DerivedCategory TauCeti

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

namespace CategoryTheory.Adjunction

variable (adj : F ⊣ G)

/-- **An adjunction of exact functors induces an adjunction on derived categories.** Both derived
functors apply the original functors degreewise. -/
noncomputable def mapDerivedCategory : F.mapDerivedCategory ⊣ G.mapDerivedCategory :=
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  (adj.mapHomologicalComplex (.up ℤ)).localization Q (HomologicalComplex.quasiIso C (.up ℤ))
    Q (HomologicalComplex.quasiIso D (.up ℤ)) F.mapDerivedCategory G.mapDerivedCategory

/-- On a complex, the unit of the derived adjunction is the unit of `F ⊣ G` in each degree. -/
lemma mapDerivedCategory_unit_app_Q_obj (K : CochainComplex C ℤ) :
    adj.mapDerivedCategory.unit.app (Q.obj K) =
      Q.map ((adj.mapHomologicalComplex (.up ℤ)).unit.app K) ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app K) := by
  simp [mapDerivedCategory, CatCommSq.iso]

/-- On a complex, the counit of the derived adjunction is the counit of `F ⊣ G` in each degree. -/
lemma mapDerivedCategory_counit_app_Q_obj (K : CochainComplex D ℤ) :
    adj.mapDerivedCategory.counit.app (Q.obj K) =
      F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
          Q.map ((adj.mapHomologicalComplex (.up ℤ)).counit.app K) := by
  simp [mapDerivedCategory, CatCommSq.iso]

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor

/-- If the identity functor is a retract of `F ⋙ G` for exact functors `F` and `G`, then the functor
that `F` induces on derived categories is faithful. -/
lemma faithful_mapDerivedCategory (r : Retract (𝟭 C) (F ⋙ G)) :
    F.mapDerivedCategory.Faithful := by
  -- The derived functor of `𝟭 C` is a retract of the composite of the derived functors.
  let i : 𝟭 (DerivedCategory C) ⟶ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
    (mapDerivedCategoryIdIso C).inv ≫ NatTrans.mapDerivedCategory r.i ≫
      (mapDerivedCategoryCompIso F G).inv
  let p : F.mapDerivedCategory ⋙ G.mapDerivedCategory ⟶ 𝟭 (DerivedCategory C) :=
    (mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory r.r ≫
      (mapDerivedCategoryIdIso C).hom
  have hip : i ≫ p = 𝟙 _ := by
    simp [i, p, ← NatTrans.mapDerivedCategory_comp_assoc]
  refine ⟨fun {X Y f g} h ↦ ?_⟩
  have key (f : X ⟶ Y) : f = i.app X ≫ G.mapDerivedCategory.map (F.mapDerivedCategory.map f) ≫
      p.app Y := by
    have hp := p.naturality f
    have hX := NatTrans.congr_app hip X
    simp only [comp_map, id_map, NatTrans.comp_app, NatTrans.id_app] at hp hX
    rw [hp, reassoc_of% hX]
  rw [key f, key g, h]

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

/-- **Reflecting compactness along an exact left adjoint.** Let `F ⊣ G` be an adjunction of exact
functors between abelian categories, such that the identity functor is a retract of `F ⋙ G`. If the
image of an object `X` under the functor that `F` induces on derived categories is compact for
coproducts, then so is `X`. -/
theorem isCompactForCoproducts_of_mapDerivedCategory_obj [UnivLE.{w₁, w₂}] (adj : F ⊣ G)
    (r : Retract (𝟭 C) (F ⋙ G)) {X : DerivedCategory C}
    (hX : IsCompactForCoproducts (F.mapDerivedCategory.obj X)) : IsCompactForCoproducts X :=
  have := faithful_mapDerivedCategory r
  have (J : Type w₁) : PreservesColimitsOfShape (Discrete J) F.mapDerivedCategory :=
    adj.mapDerivedCategory.leftAdjoint_preservesColimits.preservesColimitsOfShape
  F.mapDerivedCategory.isCompactForCoproducts_of_obj hX

end CategoryTheory.Adjunction
