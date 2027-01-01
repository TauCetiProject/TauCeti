/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic

/-!
# Adjunctions of exact functors on derived categories

Let `F : C ⥤ D` and `G : D ⥤ C` be exact functors between abelian categories. If `F` is left adjoint
to `G`, then `F.mapDerivedCategory` is left adjoint to `G.mapDerivedCategory`. No resolutions are
necessary, because both functors act on complexes degreewise. The unit and the counit of the derived
adjunction are the transformations of derived functors induced by those of `F ⊣ G`
(`CategoryTheory.Adjunction.mapDerivedCategory_unit`,
`CategoryTheory.Adjunction.mapDerivedCategory_counit`). They are isomorphisms at an object exactly
when those of `F ⊣ G` are isomorphisms at all its homology objects
(`CategoryTheory.Adjunction.isIso_mapDerivedCategory_unit_app_iff`,
`CategoryTheory.Adjunction.isIso_mapDerivedCategory_counit_app_iff`). In particular
`G.mapDerivedCategory` is fully faithful if `G` is
(`CategoryTheory.Adjunction.fullyFaithfulMapDerivedCategory`), and `F.mapDerivedCategory` is fully
faithful if `F` is (`CategoryTheory.Adjunction.fullyFaithfulMapDerivedCategoryLeft`).
In either case, membership in the derived essential image can be checked on homology
(`CategoryTheory.Adjunction.mem_essImage_mapDerivedCategory_left_iff`,
`CategoryTheory.Adjunction.mem_essImage_mapDerivedCategory_right_iff`).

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

/-- The unit of the derived adjunction is the transformation of derived functors induced by the unit
of `F ⊣ G`, up to the comparisons for the identity functor and for the composite `F ⋙ G`. -/
lemma mapDerivedCategory_unit :
    adj.mapDerivedCategory.unit = (mapDerivedCategoryIdIso C).inv ≫
      NatTrans.mapDerivedCategory adj.unit ≫ (mapDerivedCategoryCompIso F G).inv := by
  rw [Iso.eq_inv_comp, Iso.eq_comp_inv]
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C (.up ℤ)) fun K ↦ ?_
  have h : (NatTrans.mapHomologicalComplex adj.unit (.up ℤ)).app K =
      (mapHomologicalComplexIdIso C (.up ℤ)).hom.app K ≫
        (adj.mapHomologicalComplex (.up ℤ)).unit.app K ≫
          (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K := by
    ext i
    simp
  simp only [NatTrans.comp_app, mapDerivedCategory_unit_app_Q_obj, mapDerivedCategoryIdIso_hom_app,
    mapDerivedCategoryCompIso_hom_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj, h,
    Category.assoc, Functor.map_comp]
  rw [Iso.inv_hom_id_app_map_assoc, Iso.inv_hom_id_app_assoc]

/-- The counit of the derived adjunction is the transformation of derived functors induced by the
counit of `F ⊣ G`, up to the comparisons for the composite `G ⋙ F` and for the identity functor. -/
lemma mapDerivedCategory_counit :
    adj.mapDerivedCategory.counit = (mapDerivedCategoryCompIso G F).hom ≫
      NatTrans.mapDerivedCategory adj.counit ≫ (mapDerivedCategoryIdIso D).hom := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso D (.up ℤ)) fun K ↦ ?_
  have h : (adj.mapHomologicalComplex (.up ℤ)).counit.app K =
      (NatTrans.mapHomologicalComplex adj.counit (.up ℤ)).app K ≫
        (mapHomologicalComplexIdIso D (.up ℤ)).hom.app K := by
    ext i
    simp
  simp [mapDerivedCategory_counit_app_Q_obj, h,
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj_assoc,
    mapDerivedCategoryIdIso_hom_app]

/-- The unit of the derived adjunction is an isomorphism at `K` exactly when the unit of `F ⊣ G` is
an isomorphism at every homology object of `K`. -/
lemma isIso_mapDerivedCategory_unit_app_iff (K : DerivedCategory C) :
    IsIso (adj.mapDerivedCategory.unit.app K) ↔
      ∀ n : ℤ, IsIso (adj.unit.app ((homologyFunctor C n).obj K)) := by
  rw [mapDerivedCategory_unit, NatTrans.comp_app, NatTrans.comp_app, isIso_comp_left_iff,
    isIso_comp_right_iff]
  exact NatTrans.isIso_mapDerivedCategory_app_iff adj.unit K

/-- The counit of the derived adjunction is an isomorphism at `K` exactly when the counit of `F ⊣ G`
is an isomorphism at every homology object of `K`. -/
lemma isIso_mapDerivedCategory_counit_app_iff (K : DerivedCategory D) :
    IsIso (adj.mapDerivedCategory.counit.app K) ↔
      ∀ n : ℤ, IsIso (adj.counit.app ((homologyFunctor D n).obj K)) := by
  rw [mapDerivedCategory_counit, NatTrans.comp_app, NatTrans.comp_app, isIso_comp_left_iff,
    isIso_comp_right_iff]
  exact NatTrans.isIso_mapDerivedCategory_app_iff adj.counit K

/-- **Exact reflections derive to reflections.** If an exact functor `G` with an exact left adjoint
is fully faithful, then so is the functor that it induces on derived categories. -/
noncomputable def fullyFaithfulMapDerivedCategory [G.Full] [G.Faithful] :
    G.mapDerivedCategory.FullyFaithful :=
  haveI (K : DerivedCategory D) : IsIso (adj.mapDerivedCategory.counit.app K) :=
    (adj.isIso_mapDerivedCategory_counit_app_iff K).2 fun _ ↦ inferInstance
  haveI := NatIso.isIso_of_isIso_app adj.mapDerivedCategory.counit
  adj.mapDerivedCategory.fullyFaithfulROfIsIsoCounit

/-- **Exact coreflections derive to coreflections.** If an exact functor `F` with an exact right
adjoint is fully faithful, then so is the functor that it induces on derived categories. -/
noncomputable def fullyFaithfulMapDerivedCategoryLeft [F.Full] [F.Faithful] :
    F.mapDerivedCategory.FullyFaithful :=
  haveI (K : DerivedCategory C) : IsIso (adj.mapDerivedCategory.unit.app K) :=
    (adj.isIso_mapDerivedCategory_unit_app_iff K).2 fun _ ↦ inferInstance
  haveI := NatIso.isIso_of_isIso_app adj.mapDerivedCategory.unit
  adj.mapDerivedCategory.fullyFaithfulLOfIsIsoUnit

include adj

/-- For an exact adjunction with fully faithful left adjoint `F`, an object lies in the
essential image of the derived left adjoint exactly when its homology objects lie in the
essential image of `F`. -/
theorem mem_essImage_mapDerivedCategory_left_iff [F.Full] [F.Faithful] (K : DerivedCategory D) :
    F.mapDerivedCategory.essImage K ↔ ∀ n : ℤ, F.essImage ((homologyFunctor D n).obj K) := by
  have := adj.fullyFaithfulMapDerivedCategoryLeft.full
  have := adj.fullyFaithfulMapDerivedCategoryLeft.faithful
  rw [← adj.mapDerivedCategory.isIso_counit_app_iff_mem_essImage,
    adj.isIso_mapDerivedCategory_counit_app_iff]
  exact forall_congr' fun _ ↦ adj.isIso_counit_app_iff_mem_essImage

/-- For an exact adjunction with fully faithful right adjoint `G`, an object lies in the
essential image of the derived right adjoint exactly when its homology objects lie in the
essential image of `G`. -/
theorem mem_essImage_mapDerivedCategory_right_iff [G.Full] [G.Faithful] (K : DerivedCategory C) :
    G.mapDerivedCategory.essImage K ↔ ∀ n : ℤ, G.essImage ((homologyFunctor C n).obj K) := by
  have := adj.fullyFaithfulMapDerivedCategory.full
  have := adj.fullyFaithfulMapDerivedCategory.faithful
  rw [← adj.mapDerivedCategory.isIso_unit_app_iff_mem_essImage,
    adj.isIso_mapDerivedCategory_unit_app_iff]
  exact forall_congr' fun _ ↦ adj.isIso_unit_app_iff_mem_essImage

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
