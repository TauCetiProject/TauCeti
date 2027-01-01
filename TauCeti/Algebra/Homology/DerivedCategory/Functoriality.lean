/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor

import TauCeti.Algebra.Homology.Additive
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Functoriality of derived functors of exact functors

An exact functor `F : C₁ ⥤ C₂` between abelian categories induces Mathlib's derived functor
`F.mapDerivedCategory : D(C₁) ⥤ D(C₂)`, and a natural transformation `τ : F ⟶ G` of exact
functors induces the natural transformation `NatTrans.mapDerivedCategory τ` between the derived
functors. This file records that the induced natural transformations are functorial in `τ`
(`CategoryTheory.NatTrans.mapDerivedCategory_id`,
`CategoryTheory.NatTrans.mapDerivedCategory_comp`), so that an isomorphism of exact functors
induces a natural isomorphism of derived functors (`CategoryTheory.NatIso.mapDerivedCategory`).

Mathlib compares the derived functor of a composite with the composite of derived functors by
`CategoryTheory.Functor.mapDerivedCategoryCompIso`. Composing it with the natural transformation
induced by `τ : F ⋙ G ⟶ H` gives a natural transformation `F' ⋙ G' ⟶ H'` between the derived
functors; on a complex `K` it is described by
`CategoryTheory.Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj`.
The composition comparison is natural in both functors and intertwines the associators; in
particular, identifications `H ⋙ F ≅ F'` and `H ⋙ G ≅ G'` compatible with natural transformations
`F ⟶ G` and `F' ⟶ G'` induce a commutative square of derived functors
(`CategoryTheory.NatTrans.mapDerivedCategory_app_comp_mapDerivedCategoryCompIso_trans_hom_app`).
These comparisons satisfy the associativity and unit laws of a pseudofunctor
(`CategoryTheory.Functor.mapDerivedCategoryCompIso_associativity`,
`CategoryTheory.Functor.mapDerivedCategoryCompIso_left_unitality`,
`CategoryTheory.Functor.mapDerivedCategoryCompIso_right_unitality`): if two comparisons agree on
the abelian level, so do the induced comparisons on derived categories, where an identification
of an exact functor with the identity induces one of its derived functor with the identity
by `CategoryTheory.NatIso.mapDerivedCategoryToId`. On objects placed in a single degree, the
comparison is induced by the original identification in that degree. Mathlib's identification of
the derived functor of `F` on such objects with `F` itself is described through complexes by
`CategoryTheory.Functor.mapDerivedCategory_map_comp_mapDerivedCategorySingleFunctor_hom_app`.
This is the coherence used for derived restriction of module sheaves to nested open subschemes.

A morphism of complexes `f : K ⟶ F(K')` induces a morphism `Q(K) ⟶ F'(Q(K'))` in the derived
category. An identity law `f ≫ τ = 𝟙` for `τ : F ⟶ 𝟭`, or a composition law along an isomorphism
`H ≅ F ⋙ G`, between such morphisms of complexes passes to the induced morphisms
(`CategoryTheory.Functor.Q_map_comp_mapDerivedCategoryIdIso_hom_app`,
`CategoryTheory.Functor.Q_map_comp_mapDerivedCategoryFactors_inv_app_eq`).

On objects of the homotopy category, the transformation of derived functors induced by `τ : F ⟶ G`
is the image of the one that `τ` induces between the functors on homotopy categories
(`CategoryTheory.NatTrans.mapDerivedCategory_app_Qh_obj_comp_mapDerivedCategoryFactorsh_hom_app`).
On homology, the comparison of the derived functor of a composite with the composite of the derived
functors is compatible with the identifications `Hⁿ(F'(K)) ≅ F(Hⁿ(K))`
(`CategoryTheory.Functor.homologyFunctor_map_mapDerivedCategoryCompIso_hom_app`).

A natural transformation `τ : 𝟭 ⟶ F` from the identity to an exact endofunctor induces
`𝟭 ⟶ F'` on the derived category, through `mapDerivedCategoryIdIso`. On the class of a complex
`K`, this is the class of the termwise map `K ⟶ F(K)`
(`CategoryTheory.NatTrans.mapDerivedCategoryIdIso_inv_comp_mapDerivedCategory_app_Qh_obj_fac`).
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ w₄

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category* C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]
  {C₄ : Type*} [Category* C₄] [Abelian C₄] [HasDerivedCategory.{w₄} C₄]

namespace CategoryTheory.NatTrans

variable {F G H : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The natural transformation induced by the identity transformation is the identity. -/
@[simp]
lemma mapDerivedCategory_id : NatTrans.mapDerivedCategory (𝟙 F) = 𝟙 F.mapDerivedCategory := by
  rw [NatTrans.mapDerivedCategory, NatTrans.mapHomologicalComplex_id, Functor.whiskerRight_id']
  exact Localization.liftNatTrans_id ..

/-- The natural transformation induced by a composite of natural transformations is the composite
of the induced natural transformations. -/
@[simp, reassoc]
lemma mapDerivedCategory_comp (τ : F ⟶ G) (τ' : G ⟶ H) :
    NatTrans.mapDerivedCategory (τ ≫ τ') =
      NatTrans.mapDerivedCategory τ ≫ NatTrans.mapDerivedCategory τ' := by
  rw [NatTrans.mapDerivedCategory, NatTrans.mapHomologicalComplex_comp, Functor.whiskerRight_comp]
  exact (Localization.comp_liftNatTrans ..).symm

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An isomorphism of exact functors induces a natural isomorphism of their derived functors. -/
noncomputable def mapDerivedCategory (α : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) _ _ _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)) Q)

/-- The forward map of the induced isomorphism is Mathlib's induced natural transformation. -/
@[simp]
lemma mapDerivedCategory_hom (α : F ≅ G) :
    (mapDerivedCategory α).hom = NatTrans.mapDerivedCategory α.hom := (rfl)

/-- The inverse map of the induced isomorphism is Mathlib's induced natural transformation. -/
@[simp]
lemma mapDerivedCategory_inv (α : F ≅ G) :
    (mapDerivedCategory α).inv = NatTrans.mapDerivedCategory α.inv := (rfl)

/-- The induced isomorphism commutes with integer shifts. -/
instance (α : F ≅ G) : NatTrans.CommShift (mapDerivedCategory α).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (NatTrans.mapDerivedCategory α.hom) ℤ)

section ToId

variable {T : C₁ ⥤ C₁} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (α : T ≅ 𝟭 C₁)

/-- An identification of an exact endofunctor with the identity induces one on the
derived category, using the comparison for the derived functor of the identity. -/
noncomputable def mapDerivedCategoryToId : T.mapDerivedCategory ≅ 𝟭 _ :=
  mapDerivedCategory α ≪≫ Functor.mapDerivedCategoryIdIso C₁

/-- The forward comparison first applies the derived transformation induced by `α.hom`. -/
@[simp]
lemma mapDerivedCategoryToId_hom :
    (mapDerivedCategoryToId α).hom =
      NatTrans.mapDerivedCategory α.hom ≫ (Functor.mapDerivedCategoryIdIso C₁).hom := by
  simp [mapDerivedCategoryToId]

/-- The inverse comparison ends with the derived transformation induced by `α.inv`. -/
@[simp]
lemma mapDerivedCategoryToId_inv :
    (mapDerivedCategoryToId α).inv =
      (Functor.mapDerivedCategoryIdIso C₁).inv ≫ NatTrans.mapDerivedCategory α.inv := by
  simp [mapDerivedCategoryToId]

/-- The induced identification with the identity commutes with shifts. -/
instance mapDerivedCategoryToId_commShift :
    NatTrans.CommShift (mapDerivedCategoryToId α).hom ℤ := by
  rw [mapDerivedCategoryToId_hom]
  infer_instance

end ToId

end CategoryTheory.NatIso

namespace CategoryTheory.Functor

/-- On a complex `K`, the inverse of Mathlib's identification `mapDerivedCategoryIdIso`, followed
by the identification of the derived identity functor on complexes, is the image in the derived
category of the termwise identification of `K` with its image under `𝟭`. -/
@[reassoc]
lemma mapDerivedCategoryIdIso_inv_app_Q_obj_fac (K : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryIdIso C₁).inv.app (Q.obj K) ≫
        (𝟭 C₁).mapDerivedCategoryFactors.hom.app K =
      Q.map ((mapHomologicalComplexIdIso C₁ _).inv.app K) := by
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, mapDerivedCategoryIdIso_hom_app,
    Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm.trans (congrArg _ (Q.map_id _).symm)

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

/-- On an object `K` of the homotopy category, the transformation of derived functors induced by
`τ : F ⟶ G` is the image in the derived category of the transformation that `τ` induces between the
functors on homotopy categories. -/
@[reassoc]
lemma mapDerivedCategory_app_Qh_obj_comp_mapDerivedCategoryFactorsh_hom_app {F G : C₁ ⥤ C₂}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G)
    (K : HomotopyCategory C₁ (.up ℤ)) :
    (NatTrans.mapDerivedCategory τ).app (Qh.obj K) ≫ G.mapDerivedCategoryFactorsh.hom.app K =
      F.mapDerivedCategoryFactorsh.hom.app K ≫
        Qh.map ((NatTrans.mapHomotopyCategory τ (.up ℤ)).app K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have h : (HomotopyCategory.quotient C₂ _).map ((τ.mapHomologicalComplex (.up ℤ)).app K) ≫
        (G.mapHomotopyCategoryFactors (.up ℤ)).inv.app K =
      (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K ≫
        (NatTrans.mapHomotopyCategory τ (.up ℤ)).app ((HomotopyCategory.quotient C₁ _).obj K) := by
    rw [Functor.mapHomotopyCategoryFactors_inv_app, Functor.mapHomotopyCategoryFactors_inv_app,
      mapHomotopyCategory_app_quotient_obj]
    simp
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, Functor.mapDerivedCategoryFactorsh_hom_app,
    ← NatTrans.naturality_assoc, NatTrans.mapDerivedCategory_app_Q_obj_assoc,
    Iso.inv_hom_id_app_assoc, quotientCompQhIso_inv_naturality_assoc, ← Functor.map_comp, h]
  simp only [Functor.map_comp, Category.assoc]

/-- Let `τ : 𝟭 C₁ ⟶ F` be a natural transformation from the identity to an exact endofunctor. On
the class of a complex `K` in the derived category, the induced transformation
`𝟭 ⟶ F.mapDerivedCategory`, followed by the identification of `F.mapDerivedCategory` on `K` with
the class of `F(K)`, is the image of the termwise map `K ⟶ F(K)` given by `τ`. -/
@[reassoc]
lemma mapDerivedCategoryIdIso_inv_comp_mapDerivedCategory_app_Qh_obj_fac {F : C₁ ⥤ C₁}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (τ : 𝟭 C₁ ⟶ F)
    (K : CochainComplex C₁ ℤ) :
    ((Functor.mapDerivedCategoryIdIso C₁).inv ≫ NatTrans.mapDerivedCategory τ).app
        (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
      F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj K) =
    Qh.map ((HomotopyCategory.quotient _ _).map
      ((Functor.mapHomologicalComplexIdIso _ _).inv.app K ≫
        (NatTrans.mapHomologicalComplex τ _).app K)) := by
  have h := ((Functor.mapDerivedCategoryIdIso C₁).inv ≫ NatTrans.mapDerivedCategory τ).naturality
    ((quotientCompQhIso C₁).hom.app K)
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_obj] at h
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, ← reassoc_of% h, comp_app,
    mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    Functor.mapDerivedCategoryIdIso_inv_app_Q_obj_fac_assoc]
  rw [← Functor.map_comp_assoc]
  simp [Functor.mapHomotopyCategoryFactors_inv_app]

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

/-- On an object `X` placed in degree `n`, Mathlib's identification
`mapDerivedCategoryIdIso` of the derived functor of the identity with the identity is the
identification `mapDerivedCategorySingleFunctor n` of that derived functor on objects in degree
`n`. Mathlib states this in degree `0` as `mapDerivedCategoryIdIso_hom_app_singleFunctor_obj`. -/
lemma mapDerivedCategoryIdIso_hom_app_singleFunctor_obj' (X : C₁) (n : ℤ) :
    (mapDerivedCategoryIdIso C₁).hom.app ((singleFunctor C₁ n).obj X) =
      ((𝟭 C₁).mapDerivedCategorySingleFunctor n).hom.app X := by
  simp [← Q_obj_single_obj, mapDerivedCategoryIdIso_hom_app,
    mapDerivedCategorySingleFunctor_hom_app,
    HomologicalComplex.singleMapHomologicalComplex_id_hom_app, singleFunctorIsoCompQ_hom_app,
    singleFunctorIsoCompQ_inv_app]

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Mathlib's identification `mapDerivedCategorySingleFunctor n` of the derived functor of `F` on
objects in degree `n` is the image in the derived category of the identification
`mapCochainComplexSingleFunctor n` for complexes. For the inverse, see
`CategoryTheory.Functor.Q_map_comp_mapDerivedCategorySingleFunctor_inv_app`. -/
@[reassoc]
lemma mapDerivedCategory_map_comp_mapDerivedCategorySingleFunctor_hom_app (X : C₁) (n : ℤ) :
    F.mapDerivedCategory.map ((singleFunctorIsoCompQ C₁ n).inv.app X) ≫
        (F.mapDerivedCategorySingleFunctor n).hom.app X =
      F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C₁ n).obj X) ≫
        Q.map ((F.mapCochainComplexSingleFunctor n).hom.app X) ≫
          (singleFunctorIsoCompQ C₂ n).inv.app (F.obj X) := by
  simp [mapDerivedCategorySingleFunctor_hom_app, mapCochainComplexSingleFunctor,
    ← Functor.map_comp_assoc]

/-- The inverse of Mathlib's identification `mapDerivedCategorySingleFunctor n`, in terms of the
identification `mapCochainComplexSingleFunctor n` for complexes. -/
@[reassoc]
lemma Q_map_comp_mapDerivedCategorySingleFunctor_inv_app (X : C₁) (n : ℤ) :
    Q.map ((F.mapCochainComplexSingleFunctor n).hom.app X) ≫
        (singleFunctorIsoCompQ C₂ n).inv.app (F.obj X) ≫
          (F.mapDerivedCategorySingleFunctor n).inv.app X =
      F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor C₁ n).obj X) ≫
        F.mapDerivedCategory.map ((singleFunctorIsoCompQ C₁ n).inv.app X) := by
  simp [mapDerivedCategorySingleFunctor_inv_app, mapCochainComplexSingleFunctor,
    ← Functor.map_comp_assoc]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

/-- On an object placed in degree `n`, the derived comparison induced by a transformation
to the identity acts by the original component placed in degree `n`. -/
lemma mapDerivedCategory_comp_mapDerivedCategoryIdIso_hom_app_singleFunctor_obj
    {F : C₁ ⥤ C₁} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (τ : F ⟶ 𝟭 C₁) (X : C₁) (n : ℤ) :
    (mapDerivedCategory τ ≫ (Functor.mapDerivedCategoryIdIso C₁).hom).app
        ((singleFunctor C₁ n).obj X) =
      (F.mapDerivedCategorySingleFunctor n).hom.app X ≫ (singleFunctor C₁ n).map (τ.app X) := by
  rw [comp_app, mapDerivedCategory_app_singleFunctor_obj_assoc,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj', Iso.inv_hom_id_app]
  -- The identity functor fixes X definitionally inside the target of the stalk map.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {T : C₁ ⥤ C₁} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (α : T ≅ 𝟭 C₁)

/-- On a complex `K`, the induced identification with the identity is the localization of the
termwise identification `α`, up to the identification of the derived functor on complexes. -/
lemma mapDerivedCategoryToId_hom_app_Q_obj (K : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryToId α).hom.app (Q.obj K) =
      T.mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((NatTrans.mapHomologicalComplex α.hom (.up ℤ)).app K ≫
          (Functor.mapHomologicalComplexIdIso _ _).hom.app K) := by
  simp [NatTrans.mapDerivedCategory_app_Q_obj, Functor.mapDerivedCategoryIdIso_hom_app]

/-- On an object placed in degree `n`, the induced identification with the identity is the
component of `α` placed in degree `n`. -/
lemma mapDerivedCategoryToId_hom_app_singleFunctor_obj (X : C₁) (n : ℤ) :
    (mapDerivedCategoryToId α).hom.app ((singleFunctor C₁ n).obj X) =
      (T.mapDerivedCategorySingleFunctor n).hom.app X ≫
        (singleFunctor C₁ n).map (α.hom.app X) := by
  rw [mapDerivedCategoryToId_hom]
  exact NatTrans.mapDerivedCategory_comp_mapDerivedCategoryIdIso_hom_app_singleFunctor_obj _ X n

end CategoryTheory.NatIso

namespace CategoryTheory.Functor

section Comp

variable (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) {H : C₁ ⥤ C₃}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- On the image of a complex `K`, the comparison `F' ⋙ G' ⟶ H'` of derived functors induced by
`τ : F ⋙ G ⟶ H` is `Q` applied to `τ` on the terms of `K`, up to the identifications
`mapDerivedCategoryFactors` of the derived functors on complexes. -/
@[reassoc]
lemma mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj (τ : F ⋙ G ⟶ H)
    (K : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryCompIso F G).hom.app (Q.obj K) ≫
      (NatTrans.mapDerivedCategory τ).app (Q.obj K) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj K) ≫
          Q.map ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) ≫
            H.mapDerivedCategoryFactors.inv.app K := by
  simp [mapDerivedCategoryCompIso_hom_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj]

end Comp

section Naturality

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  {F F' : A ⥤ B} {G G' : B ⥤ C}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

/-- On a cochain complex, the comparison for composition is the composite of the two
termwise identifications. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_app_Q_obj_comp_mapDerivedCategoryFactors_hom_app
    (F : A ⥤ B) (G : B ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex A ℤ) :
    (mapDerivedCategoryCompIso F G).hom.app (Q.obj K) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  have hQ := (Q : CochainComplex C ℤ ⥤ DerivedCategory C).map_id
    (((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj K)
  have h := mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj_assoc
    F G (𝟙 (F ⋙ G)) K ((F ⋙ G).mapDerivedCategoryFactors.hom.app K)
  simp only [NatTrans.mapDerivedCategory_id, NatTrans.id_app, Category.id_comp,
    NatTrans.mapHomologicalComplex_id, Iso.inv_hom_id_app, hQ] at h
  -- Normalize the termwise composite and the composite of termwise functors to the same complex.
  dsimp only [Functor.mapHomologicalComplex, Functor.comp_obj, Functor.comp_map] at h ⊢
  simpa only [Category.id_comp, Category.comp_id] using h

/-- On homology, the comparison for composition is compatible with the identifications of the
homology of the derived functors: the two isomorphisms from `Hⁿ(G'(F'(K)))` to `G(F(Hⁿ(K)))`, for
the derived functors `F'` and `G'`, agree. -/
@[reassoc]
theorem homologyFunctor_map_mapDerivedCategoryCompIso_hom_app (F : A ⥤ B) (G : B ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : DerivedCategory A) (n : ℤ) :
    (homologyFunctor C n).map ((mapDerivedCategoryCompIso F G).hom.app K) ≫
        ((F ⋙ G).mapDerivedCategoryCompHomologyFunctorIso n).hom.app K =
      (G.mapDerivedCategoryCompHomologyFunctorIso n).hom.app (F.mapDerivedCategory.obj K) ≫
        G.map ((F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app K) := by
  suffices h : whiskerRight (mapDerivedCategoryCompIso F G).hom (homologyFunctor C n) ≫
      ((F ⋙ G).mapDerivedCategoryCompHomologyFunctorIso n).hom =
        whiskerLeft F.mapDerivedCategory (G.mapDerivedCategoryCompHomologyFunctorIso n).hom ≫
          whiskerRight (F.mapDerivedCategoryCompHomologyFunctorIso n).hom G from
    NatTrans.congr_app h K
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun L ↦ ?_
  have hη := (G.mapDerivedCategoryCompHomologyFunctorIso n).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app L)
  have hQ := congrArg ((homologyFunctor C n).map ·)
    (mapDerivedCategoryCompIso_hom_app_Q_obj_comp_mapDerivedCategoryFactors_hom_app F G L)
  simp only [Functor.comp_map, comp_obj, Functor.map_comp,
    mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj] at hη hQ
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj, Functor.map_comp]
  rw [reassoc_of% hQ, ← reassoc_of% hη, (L.sc n).mapHomologyIso_comp_hom F G,
    Iso.inv_hom_id_app_map_assoc, Functor.comp_map, Category.assoc]
  -- The termwise composite and the composite of the termwise functors are the same complex by
  -- definition.
  rfl

/-- The composition comparison for exact derived functors is natural in the first functor. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_naturality_left (τ : F ⟶ F') (G : B ⥤ C)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (mapDerivedCategoryCompIso F G).hom ≫ (whiskerRight τ G).mapDerivedCategory =
      whiskerRight τ.mapDerivedCategory G.mapDerivedCategory ≫
        (mapDerivedCategoryCompIso F' G).hom := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K ↦ ?_
  simp only [NatTrans.comp_app, whiskerRight_app]
  rw [mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  rw [← cancel_mono ((F' ⋙ G).mapDerivedCategoryFactors.hom.app K)]
  simp only [Category.assoc,
    mapDerivedCategoryCompIso_hom_app_Q_obj_comp_mapDerivedCategoryFactors_hom_app]
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  rw [Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, ← G.mapDerivedCategory.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, G.mapDerivedCategory.map_comp, Category.assoc,
    mapDerivedCategoryFactors_hom_naturality]
  have hK : (NatTrans.mapHomologicalComplex (whiskerRight τ G) (.up ℤ)).app K =
      (G.mapHomologicalComplex (.up ℤ)).map ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) := by
    ext n
    simp
  rw [hK]

/-- The composition comparison for exact derived functors is natural in the second functor. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_naturality_right (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (τ : G ⟶ G') :
    (mapDerivedCategoryCompIso F G).hom ≫ (whiskerLeft F τ).mapDerivedCategory =
      whiskerLeft F.mapDerivedCategory τ.mapDerivedCategory ≫
        (mapDerivedCategoryCompIso F G').hom := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K ↦ ?_
  simp only [NatTrans.comp_app, whiskerLeft_app]
  rw [mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  rw [← cancel_mono ((F ⋙ G').mapDerivedCategoryFactors.hom.app K)]
  simp only [Category.assoc,
    mapDerivedCategoryCompIso_hom_app_Q_obj_comp_mapDerivedCategoryFactors_hom_app]
  rw [← τ.mapDerivedCategory.naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  simp only [Category.comp_id]
  have hK : (NatTrans.mapHomologicalComplex (whiskerLeft F τ) (.up ℤ)).app K =
      (NatTrans.mapHomologicalComplex τ (.up ℤ)).app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
    ext n
    simp
  rw [hK]

end Naturality

section ImageComplexes

/-! ### Morphisms into images of complexes

A morphism of complexes `f : K ⟶ F(K')` induces the morphism
`Q.map f ≫ F.mapDerivedCategoryFactors.inv.app K' : Q(K) ⟶ F'(Q(K'))` in the derived category.
The two lemmas below transport an identity law and a composition law for such morphisms, stated
on complexes, to the derived category. -/

/-- Let `τ : F ⟶ 𝟭 C₁` be a natural transformation from an exact functor to the identity, and
`f : K ⟶ F(K)` a morphism of complexes whose composite with `τ` is the identity. Then the induced
morphism `Q(K) ⟶ F'(Q(K))` in the derived category, followed by the derived `τ` and Mathlib's
identification `mapDerivedCategoryIdIso`, is the identity. -/
lemma Q_map_comp_mapDerivedCategoryIdIso_hom_app {F : C₁ ⥤ C₁}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (τ : F ⟶ 𝟭 C₁)
    {K : CochainComplex C₁ ℤ} (f : K ⟶ (F.mapHomologicalComplex (.up ℤ)).obj K)
    (hf : f ≫ (NatTrans.mapHomologicalComplex τ (.up ℤ)).app K = 𝟙 K) :
    (Q.map f ≫ F.mapDerivedCategoryFactors.inv.app K) ≫
      (NatTrans.mapDerivedCategory τ).app (Q.obj K) ≫
        (mapDerivedCategoryIdIso C₁).hom.app _ = 𝟙 (Q.obj K) := by
  have hf' : f ≫ (NatTrans.mapHomologicalComplex τ (.up ℤ)).app K ≫
      (mapHomologicalComplexIdIso C₁ (.up ℤ)).hom.app K = 𝟙 K := by
    rw [reassoc_of% hf]
    ext
    simp
  rw [NatTrans.mapDerivedCategory_app_Q_obj, mapDerivedCategoryIdIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hf',
    CategoryTheory.Functor.map_id]

variable {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃} {H : C₁ ⥤ C₃}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Let `e : H ≅ F ⋙ G` be an isomorphism of exact functors, and let `f : K ⟶ G(K')`,
`f' : K' ⟶ F(K'')` and `g : K ⟶ H(K'')` be morphisms of complexes such that `g` followed by `e`
is `f` followed by `G(f')`. Then the morphism `Q(K) ⟶ H'(Q(K''))` induced by `g` is the one
induced by `f`, followed by `G'` of the one induced by `f'`, the comparison
`mapDerivedCategoryCompIso` and the derived `e⁻¹`. -/
lemma Q_map_comp_mapDerivedCategoryFactors_inv_app_eq (e : H ≅ F ⋙ G)
    {K : CochainComplex C₃ ℤ} {K' : CochainComplex C₂ ℤ} {K'' : CochainComplex C₁ ℤ}
    (f : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj K')
    (f' : K' ⟶ (F.mapHomologicalComplex (.up ℤ)).obj K'')
    (g : K ⟶ (H.mapHomologicalComplex (.up ℤ)).obj K'')
    (hg : g ≫ (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K'' =
      f ≫ (G.mapHomologicalComplex (.up ℤ)).map f') :
    Q.map g ≫ H.mapDerivedCategoryFactors.inv.app K'' =
      (Q.map f ≫ G.mapDerivedCategoryFactors.inv.app K') ≫
        G.mapDerivedCategory.map (Q.map f' ≫ F.mapDerivedCategoryFactors.inv.app K'') ≫
          (mapDerivedCategoryCompIso F G).hom.app _ ≫
            (NatTrans.mapDerivedCategory e.inv).app (Q.obj K'') := by
  have hg' : g = f ≫ (G.mapHomologicalComplex (.up ℤ)).map f' ≫
      (NatTrans.mapHomologicalComplex e.inv (.up ℤ)).app K'' := by
    rw [← reassoc_of% hg]
    ext n : 1
    simp
  rw [mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj, hg']
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc _ (F.mapDerivedCategoryFactors.inv.app K''),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have h := G.mapDerivedCategoryFactors.inv.naturality f'
  dsimp only [Functor.comp_obj, Functor.comp_map] at h
  rw [← reassoc_of% h, Iso.inv_hom_id_app_assoc]

end ImageComplexes

section Associativity

variable (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₃ ⥤ C₄) {FG : C₁ ⥤ C₃} {GH : C₂ ⥤ C₄}
  {FGH : C₁ ⥤ C₄}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [FG.Additive] [PreservesFiniteLimits FG] [PreservesFiniteColimits FG]
  [GH.Additive] [PreservesFiniteLimits GH] [PreservesFiniteColimits GH]
  [FGH.Additive] [PreservesFiniteLimits FGH] [PreservesFiniteColimits FGH]

/-- Associativity of the comparisons of derived functors of composites. Let `τ₁, τ₂` and `τ₃, τ₄`
be two ways of comparing `F ⋙ G ⋙ H` with an exact functor `FGH`, through `FG` and through `GH`,
which agree on the abelian level. Then the induced comparisons of
`F.mapDerivedCategory ⋙ G.mapDerivedCategory ⋙ H.mapDerivedCategory` with
`FGH.mapDerivedCategory`, each built from `mapDerivedCategoryCompIso` and the derived
`τᵢ`, agree as well. -/
theorem mapDerivedCategoryCompIso_associativity (τ₁ : F ⋙ G ⟶ FG) (τ₂ : FG ⋙ H ⟶ FGH)
    (τ₃ : G ⋙ H ⟶ GH) (τ₄ : F ⋙ GH ⟶ FGH)
    (h : whiskerRight τ₁ H ≫ τ₂ = (associator F G H).hom ≫ whiskerLeft F τ₃ ≫ τ₄) :
    whiskerRight ((mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory τ₁)
        H.mapDerivedCategory ≫
      (mapDerivedCategoryCompIso FG H).hom ≫ NatTrans.mapDerivedCategory τ₂ =
    (associator _ _ _).hom ≫
      whiskerLeft F.mapDerivedCategory
        ((mapDerivedCategoryCompIso G H).hom ≫ NatTrans.mapDerivedCategory τ₃) ≫
      (mapDerivedCategoryCompIso F GH).hom ≫ NatTrans.mapDerivedCategory τ₄ := by
  -- Both sides are determined by their values on complexes `Q.obj K`, followed by the
  -- identification of `FGH'` on complexes. There, each comparison is computed by
  -- `mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj`, after moving
  -- `F'(Q.obj K)` to `Q.obj (F K)` by naturality on the right. Both sides become `Q` of chain
  -- maps, which agree termwise by `h` (`hK`).
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C₁ (.up ℤ)) fun K ↦ ?_
  have hK : (H.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex τ₁ (.up ℤ)).app K) ≫
      (NatTrans.mapHomologicalComplex τ₂ (.up ℤ)).app K =
      (NatTrans.mapHomologicalComplex τ₃ (.up ℤ)).app ((F.mapHomologicalComplex _).obj K) ≫
        (NatTrans.mapHomologicalComplex τ₄ (.up ℤ)).app K := by
    ext n
    simpa using congr_app h (K.X n)
  rw [← cancel_mono (FGH.mapDerivedCategoryFactors.hom.app K)]
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app,
    Category.id_comp, Category.assoc,
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj_assoc, Iso.inv_hom_id_app,
    Functor.comp_obj, Category.comp_id]
  rw [← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc,
    ← H.mapDerivedCategory.map_comp_assoc]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  simp only [Category.assoc,
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj_assoc, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app_assoc, Functor.comp_obj, Category.comp_id, Functor.map_comp,
    mapDerivedCategoryFactors_hom_naturality_assoc]
  simp only [← Q.map_comp, hK]

end Associativity

section Associator

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  [HasDerivedCategory.{w₄} D]
  (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The associator of exact functors induces the associator of their derived functors,
via the composition comparisons. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_assoc :
    whiskerRight (mapDerivedCategoryCompIso F G).hom H.mapDerivedCategory ≫
      (mapDerivedCategoryCompIso (F ⋙ G) H).hom ≫ (associator F G H).hom.mapDerivedCategory =
    (associator F.mapDerivedCategory G.mapDerivedCategory H.mapDerivedCategory).hom ≫
      whiskerLeft F.mapDerivedCategory (mapDerivedCategoryCompIso G H).hom ≫
      (mapDerivedCategoryCompIso F (G ⋙ H)).hom := by
  simpa using mapDerivedCategoryCompIso_associativity F G H (𝟙 (F ⋙ G))
    (associator F G H).hom (𝟙 (G ⋙ H)) (𝟙 (F ⋙ G ⋙ H)) (by simp)

/-- The inverse associator of exact functors induces the inverse associator on derived
categories, via the composition comparisons. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_assoc_inv :
    (mapDerivedCategoryCompIso F (G ⋙ H)).hom ≫ (associator F G H).inv.mapDerivedCategory =
    whiskerLeft F.mapDerivedCategory (mapDerivedCategoryCompIso G H).inv ≫
      (associator F.mapDerivedCategory G.mapDerivedCategory H.mapDerivedCategory).inv ≫
      whiskerRight (mapDerivedCategoryCompIso F G).hom H.mapDerivedCategory ≫
      (mapDerivedCategoryCompIso (F ⋙ G) H).hom := by
  rw [← cancel_epi (whiskerLeft F.mapDerivedCategory (mapDerivedCategoryCompIso G H).hom),
    ← cancel_mono ((NatIso.mapDerivedCategory (associator F G H)).hom)]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id', Category.id_comp]
  simp only [NatIso.mapDerivedCategory_hom, mapDerivedCategoryCompIso_hom_assoc,
    Iso.inv_hom_id_assoc, ← NatTrans.mapDerivedCategory_comp, Iso.inv_hom_id,
    NatTrans.mapDerivedCategory_id, Category.comp_id]

end Associator

section Unitality

/-- Left unit law for the comparisons of derived functors of composites. If `σ : F ⟶ 𝟭 C₁`
identifies `F` with the identity and `τ : F ⋙ G ⟶ G` is the induced comparison, then the
comparison of `F' ⋙ G'` with `G'` induced by `τ` is the one induced by `σ'` and Mathlib's
`mapDerivedCategoryIdIso`. -/
theorem mapDerivedCategoryCompIso_left_unitality {F : C₁ ⥤ C₁} {G : C₁ ⥤ C₂}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (σ : F ⟶ 𝟭 C₁) (τ : F ⋙ G ⟶ G)
    (h : τ = whiskerRight σ G ≫ (leftUnitor G).hom) :
    (mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory τ =
      whiskerRight (NatTrans.mapDerivedCategory σ ≫ (mapDerivedCategoryIdIso C₁).hom)
        G.mapDerivedCategory ≫ (leftUnitor _).hom := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C₁ (.up ℤ)) fun K ↦ ?_
  have hK : (NatTrans.mapHomologicalComplex τ (.up ℤ)).app K =
      (G.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex σ (.up ℤ)).app K ≫
        (mapHomologicalComplexIdIso C₁ (.up ℤ)).hom.app K) := by
    ext n
    simpa using congr_app h (K.X n)
  rw [← cancel_mono (G.mapDerivedCategoryFactors.hom.app K)]
  simp only [NatTrans.comp_app, Category.assoc,
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj_assoc, Iso.inv_hom_id_app,
    Functor.comp_obj, Category.comp_id]
  simp only [whiskerRight_app, leftUnitor_hom_app, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj,
    mapDerivedCategoryIdIso_hom_app, Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp, hK]
  rw [Functor.map_comp_assoc, mapDerivedCategoryFactors_hom_naturality]

/-- Right unit law for the comparisons of derived functors of composites. If `σ : G ⟶ 𝟭 C₂`
identifies `G` with the identity and `τ : F ⋙ G ⟶ F` is the induced comparison, then the
comparison of `F' ⋙ G'` with `F'` induced by `τ` is the one induced by `σ'` and Mathlib's
`mapDerivedCategoryIdIso`. -/
theorem mapDerivedCategoryCompIso_right_unitality {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₂}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (σ : G ⟶ 𝟭 C₂) (τ : F ⋙ G ⟶ F)
    (h : τ = whiskerLeft F σ ≫ (rightUnitor F).hom) :
    (mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory τ =
      whiskerLeft F.mapDerivedCategory
        (NatTrans.mapDerivedCategory σ ≫ (mapDerivedCategoryIdIso C₂).hom) ≫
        (rightUnitor _).hom := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso C₁ (.up ℤ)) fun K ↦ ?_
  have hK : (NatTrans.mapHomologicalComplex τ (.up ℤ)).app K =
      (NatTrans.mapHomologicalComplex σ (.up ℤ)).app ((F.mapHomologicalComplex _).obj K) ≫
        (mapHomologicalComplexIdIso C₂ (.up ℤ)).hom.app ((F.mapHomologicalComplex _).obj K) := by
    ext n
    simpa using congr_app h (K.X n)
  -- Move `F'(Q.obj K)` to `Q.obj (F K)` by naturality of the comparison of `G'` with `𝟭`.
  have hF := (NatTrans.mapDerivedCategory σ ≫ (mapDerivedCategoryIdIso C₂).hom).naturality
    (F.mapDerivedCategoryFactors.hom.app K)
  simp only [NatTrans.comp_app, Functor.comp_obj, Functor.id_map, Category.assoc] at hF
  rw [← cancel_mono (F.mapDerivedCategoryFactors.hom.app K)]
  simp only [NatTrans.comp_app, Category.assoc,
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj_assoc, Iso.inv_hom_id_app,
    Category.comp_id, whiskerLeft_app, rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj,
    ← hF]
  simp only [NatTrans.mapDerivedCategory_app_Q_obj, mapDerivedCategoryIdIso_hom_app,
    Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp, hK]

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Inserting the identity before the derived functor of `F` and comparing with the derived
functor of `𝟭 C₁ ⋙ F` is the transformation induced by the inverse left unitor. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_left_unitality_inv :
    whiskerRight (mapDerivedCategoryIdIso C₁).inv F.mapDerivedCategory ≫
        (mapDerivedCategoryCompIso (𝟭 C₁) F).hom =
      (leftUnitor _).hom ≫ NatTrans.mapDerivedCategory (leftUnitor F).inv := by
  rw [← isoWhiskerRight_inv, Iso.inv_comp_eq, ← NatIso.mapDerivedCategory_inv, ← Category.assoc,
    Iso.eq_comp_inv, NatIso.mapDerivedCategory_hom,
    mapDerivedCategoryCompIso_left_unitality (𝟙 _) (leftUnitor F).hom (by ext; simp),
    NatTrans.mapDerivedCategory_id, Category.id_comp, isoWhiskerRight_hom]

/-- Inserting the identity after the derived functor of `F` and comparing with the derived
functor of `F ⋙ 𝟭 C₂` is the transformation induced by the inverse right unitor. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_right_unitality_inv :
    whiskerLeft F.mapDerivedCategory (mapDerivedCategoryIdIso C₂).inv ≫
        (mapDerivedCategoryCompIso F (𝟭 C₂)).hom =
      (rightUnitor _).hom ≫ NatTrans.mapDerivedCategory (rightUnitor F).inv := by
  rw [← isoWhiskerLeft_inv, Iso.inv_comp_eq, ← NatIso.mapDerivedCategory_inv, ← Category.assoc,
    Iso.eq_comp_inv, NatIso.mapDerivedCategory_hom,
    mapDerivedCategoryCompIso_right_unitality (𝟙 _) (rightUnitor F).hom (by ext; simp),
    NatTrans.mapDerivedCategory_id, Category.id_comp, isoWhiskerLeft_hom]

end Unitality

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  (H : A ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {F G : B ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {F' G' : A ⥤ C} [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {τ : F ⟶ G} {τ' : F' ⟶ G'}

/-- If `e₁ : H ⋙ F ≅ F'` and `e₂ : H ⋙ G ≅ G'` identify the whiskering of `τ : F ⟶ G` by an exact
functor `H` with `τ' : F' ⟶ G'`, then the induced identifications of derived functors identify the
transformation induced by `τ` at the image of an object `X` under the derived functor of `H` with
the one induced by `τ'` at `X`. -/
@[reassoc]
lemma mapDerivedCategory_app_comp_mapDerivedCategoryCompIso_trans_hom_app (e₁ : H ⋙ F ≅ F')
    (e₂ : H ⋙ G ≅ G') (comm : Functor.whiskerLeft H τ ≫ e₂.hom = e₁.hom ≫ τ')
    (X : DerivedCategory A) :
    τ.mapDerivedCategory.app (H.mapDerivedCategory.obj X) ≫
        (Functor.mapDerivedCategoryCompIso H G ≪≫ NatIso.mapDerivedCategory e₂).hom.app X =
      (Functor.mapDerivedCategoryCompIso H F ≪≫ NatIso.mapDerivedCategory e₁).hom.app X ≫
        τ'.mapDerivedCategory.app X := by
  have h₁ := congr_app (Functor.mapDerivedCategoryCompIso_hom_naturality_right H τ) X
  have h₂ := congr_app (congrArg NatTrans.mapDerivedCategory comm) X
  simp only [mapDerivedCategory_comp, comp_app, Functor.whiskerLeft_app] at h₁ h₂
  simp only [Iso.trans_hom, comp_app, NatIso.mapDerivedCategory_hom, ← reassoc_of% h₁, h₂,
    Category.assoc]

end CategoryTheory.NatTrans
