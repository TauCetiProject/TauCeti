/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Coherence

-- `derivedRestrictEquivalence_counitIso` unfolds `restrictEquivalence`, and its counit
-- `restrictFunctorInvCompHomIso` into the comparisons that define `derivedRestrictComp`.
import all TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-!
# Derived restriction to open subschemes

For an open immersion `f : X ⟶ Y`, restriction of module sheaves
`AlgebraicGeometry.Scheme.Modules.restrictFunctor f` is exact: it is a left adjoint in Mathlib, and
additive and a right adjoint in Tau Ceti (`Scheme.Modules.restrictFunctorIsRightAdjoint`). Its
derived functor `AlgebraicGeometry.Scheme.Hom.derivedRestrict f : D(𝒪_Y) ⥤ D(𝒪_X)`,
`K ↦ K|_X`, is Mathlib's `Functor.mapDerivedCategory`, so it is a triangulated functor and Mathlib's
API for derived functors of exact functors applies to it directly: on complexes through
`Functor.mapDerivedCategoryFactors`, and on sheaves placed in one degree through
`Functor.mapDerivedCategorySingleFunctor`. Derived restriction restricts objects and morphisms of
derived categories; the following comparisons identify iterated restrictions with direct ones.

* `Scheme.Hom.derivedRestrictComp f g h w`: for open immersions with `w : f ≫ g = h`, the
  comparison `(K|_Y)|_X ≅ K|_X` induced by `Scheme.Modules.restrictFunctorComp` and
  `Scheme.Modules.restrictFunctorCongr`, with its values on complexes, on complexes in the
  homotopy category, and on sheaves placed in one degree.
* `Scheme.Hom.restrictIsoDerivedRestrict`: an isomorphism `P ≅ E|_Y` of a complex with a derived
  restriction restricts along `X ⟶ Y` to an isomorphism `P|_X ≅ E|_X`.
* `Scheme.derivedRestrictId X`: derived restriction along the identity of `X` is the identity.
* `Scheme.derivedRestrictIdObjQObjIsoStandard`: identity restriction into the standard derived
  category gives the standard localization of the same complex.
* `Scheme.Hom.derivedRestrictComp_associativity`: for three composable open immersions the two
  comparisons of the threefold restriction with the restriction along the composite agree;
  `TauCeti.AlgebraicGeometry.Coherent.derivedRestrictComp_homOfLE_associativity` is the case of
  nested opens `W ≤ V ≤ U` of a scheme, `((K|_U)|_V)|_W ≅ K|_W`.
* `Scheme.Hom.derivedRestrictComp_id_comp`, `Scheme.Hom.derivedRestrictComp_comp_id`: for a
  composite with an identity, the comparison is induced by `Scheme.derivedRestrictId`.
* `Scheme.Modules.derivedRestrictEquivalence`: derived restriction along an isomorphism of schemes
  is a triangulated equivalence, with inverse the derived restriction along the inverse; for
  instance restriction to the open `⊤` is. Its unit and counit are the comparisons of the iterated
  restrictions with the identity (`Scheme.Modules.derivedRestrictEquivalence_unitIso`,
  `Scheme.Modules.derivedRestrictEquivalence_counitIso`).
* `Scheme.Opens.isZero_derivedRestrict_derivedRestrict_of_isZero`: if `K` vanishes on an open `V`,
  then `K|_U` vanishes on `U ⊓ V`.

These comparisons are used to formulate the gluing of morphisms and objects of derived
categories of module sheaves along open covers.

## References

* [Stacks: Lemma 20.45.2](https://stacks.math.columbia.edu/tag/0D66), where restriction of
  derived morphisms to opens is composed through these comparisons.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ w₄ u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y Z T : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
  [HasDerivedCategory.{w₂} Y.Modules] [HasDerivedCategory.{w₃} Z.Modules]
  [HasDerivedCategory.{w₄} T.Modules]

/-- Derived restriction `K ↦ K|_X` along an open immersion `f : X ⟶ Y`: the functor
`D(𝒪_Y) ⥤ D(𝒪_X)` induced by the exact functor `Scheme.Modules.restrictFunctor f`. It is an
abbreviation, so that Mathlib's API for `Functor.mapDerivedCategory` (its shift and triangulated
structure, its values on complexes and on sheaves in one degree) applies to it. -/
noncomputable abbrev derivedRestrict (f : X ⟶ Y) [IsOpenImmersion f] :
    DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  (Modules.restrictFunctor f).mapDerivedCategory

/-- For open immersions `f : X ⟶ Y`, `g : Y ⟶ Z` and `h : X ⟶ Z` with `f ≫ g = h`, the
comparison `(K|_Y)|_X ≅ K|_X` of derived restrictions: Mathlib's
`Functor.mapDerivedCategoryCompIso` followed by the natural isomorphism induced by the comparison
`Scheme.Modules.restrictFunctorComp` and `Scheme.Modules.restrictFunctorCongr` of restrictions of
module sheaves. -/
noncomputable def derivedRestrictComp (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h] :
    g.derivedRestrict ⋙ f.derivedRestrict ≅ h.derivedRestrict :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory ((restrictFunctorComp f g).symm ≪≫ restrictFunctorCongr w)

section

variable (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]

/-- `derivedRestrictComp` is the composite of `Functor.mapDerivedCategoryCompIso` with the
natural transformation induced by the comparison of restrictions of module sheaves. -/
lemma derivedRestrictComp_hom :
    (derivedRestrictComp f g h w).hom = (Functor.mapDerivedCategoryCompIso _ _).hom ≫
      NatTrans.mapDerivedCategory
        ((restrictFunctorComp f g).inv ≫ (restrictFunctorCongr w).hom) := by
  simp [derivedRestrictComp]

/-- The inverse of `derivedRestrictComp` is the natural transformation induced by the inverse
comparison of restrictions of module sheaves, followed by the inverse of
`Functor.mapDerivedCategoryCompIso`. -/
lemma derivedRestrictComp_inv :
    (derivedRestrictComp f g h w).inv = NatTrans.mapDerivedCategory
        ((restrictFunctorCongr w).inv ≫ (restrictFunctorComp f g).hom) ≫
      (Functor.mapDerivedCategoryCompIso _ _).inv := by
  simp [derivedRestrictComp]

/-- On a complex `K`, the comparison `derivedRestrictComp` is the localization of the termwise
comparison of restrictions of module sheaves, up to the identifications of derived restriction on
complexes. -/
@[reassoc]
lemma derivedRestrictComp_hom_app_Q_obj (K : CochainComplex Z.Modules ℤ) :
    (derivedRestrictComp f g h w).hom.app (Q.obj K) =
      f.derivedRestrict.map ((Modules.restrictFunctor g).mapDerivedCategoryFactors.hom.app K) ≫
        (Modules.restrictFunctor f).mapDerivedCategoryFactors.hom.app
          (((Modules.restrictFunctor g).mapHomologicalComplex _).obj K) ≫
          Q.map ((NatTrans.mapHomologicalComplex
            ((restrictFunctorComp f g).inv ≫ (restrictFunctorCongr w).hom) (.up ℤ)).app K) ≫
            (Modules.restrictFunctor h).mapDerivedCategoryFactors.inv.app K := by
  rw [derivedRestrictComp_hom, NatTrans.comp_app]
  exact Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj _ _ _ K

/-- On a module sheaf `M` placed in degree `n`, the comparison `derivedRestrictComp` is the
comparison `(M|_Y)|_X ≅ M|_X` of restrictions of `M` placed in degree `n`, up to the
identifications of derived restriction on sheaves in one degree. -/
@[reassoc]
lemma derivedRestrictComp_hom_app_singleFunctor_obj (M : Z.Modules) (n : ℤ) :
    (derivedRestrictComp f g h w).hom.app ((singleFunctor _ n).obj M) =
      f.derivedRestrict.map
          (((Modules.restrictFunctor g).mapDerivedCategorySingleFunctor n).hom.app M) ≫
        ((Modules.restrictFunctor f).mapDerivedCategorySingleFunctor n).hom.app _ ≫
          (singleFunctor _ n).map
            ((restrictFunctorComp f g).inv.app M ≫ (restrictFunctorCongr w).hom.app M) ≫
            ((Modules.restrictFunctor h).mapDerivedCategorySingleFunctor n).inv.app M := by
  rw [derivedRestrictComp_hom, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app_assoc,
    NatTrans.comp_app]

/-- On the image of a complex `K` in the homotopy category, the comparison `derivedRestrictComp` is
the localization of the termwise comparison of restrictions of module sheaves, up to the
identifications `Functor.mapDerivedCategoryFactorsh` of derived restriction on the homotopy
category. -/
@[reassoc]
lemma derivedRestrictComp_hom_app_Qh_obj (K : CochainComplex Z.Modules ℤ) :
    (derivedRestrictComp f g h w).hom.app (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
      (Modules.restrictFunctor h).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient _ _).obj K) =
    f.derivedRestrict.map ((Modules.restrictFunctor g).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient _ _).obj K)) ≫
      (Modules.restrictFunctor f).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient _ _).obj
          (((Modules.restrictFunctor g).mapHomologicalComplex _).obj K)) ≫
        Qh.map ((HomotopyCategory.quotient _ _).map ((NatTrans.mapHomologicalComplex
          ((restrictFunctorComp f g).inv ≫ (restrictFunctorCongr w).hom) _).app K)) := by
  have h₁ := (derivedRestrictComp f g h w).hom.naturality
    ((quotientCompQhIso Z.Modules).hom.app K)
  have h₂ := (quotientCompQhIso X.Modules).inv.naturality ((NatTrans.mapHomologicalComplex
    ((restrictFunctorComp f g).inv ≫ (restrictFunctorCongr w).hom) _).app K)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  simp only [Functor.mapDerivedCategoryFactorsh_hom_app,
    Functor.mapHomotopyCategoryFactors_inv_app, CategoryTheory.Functor.map_id]
  rw [← reassoc_of% h₁, derivedRestrictComp_hom_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  -- The objects `((restrictFunctor g ⋙ restrictFunctor f).mapHomologicalComplex _).obj K` and
  -- `((restrictFunctor f).mapHomologicalComplex _).obj (((restrictFunctor g).mapHomologicalComplex
  -- _).obj K)` agree by definition, hence `erw`.
  erw [reassoc_of% h₂]
  simp only [Functor.comp_obj, Functor.mapHomotopyCategory_obj,
    NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, Functor.map_comp, Category.comp_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_map_assoc]
  -- The two sides differ only in these objects and in writing `g.derivedRestrict` for
  -- `(restrictFunctor g).mapDerivedCategory`, which is its definition.
  rfl

/-- The comparison `derivedRestrictComp` commutes with the shifts of derived categories. -/
instance : NatTrans.CommShift (derivedRestrictComp f g h w).hom ℤ := by
  rw [derivedRestrictComp_hom]
  infer_instance

end

/-- For open immersions `g : Y ⟶ Z`, `φ : X ⟶ Y` and `k : X ⟶ Z` with `φ ≫ g = k`, an
isomorphism of a complex `P` with the derived restriction of `E` along `g` restricts along `φ`
to an isomorphism of `P|_X` with the derived restriction of `E` along `k`: the composite of
`Functor.mapDerivedCategoryFactors`, the derived restriction of the given isomorphism, and
`derivedRestrictComp`. -/
noncomputable def restrictIsoDerivedRestrict (g : Y ⟶ Z) [IsOpenImmersion g] (φ : X ⟶ Y)
    [IsOpenImmersion φ] (k : X ⟶ Z) [IsOpenImmersion k] (hk : φ ≫ g = k)
    {E : DerivedCategory Z.Modules} {P : CochainComplex Y.Modules ℤ}
    (e : Q.obj P ≅ g.derivedRestrict.obj E) :
    Q.obj (((Modules.restrictFunctor φ).mapHomologicalComplex (.up ℤ)).obj P) ≅
      k.derivedRestrict.obj E :=
  ((Modules.restrictFunctor φ).mapDerivedCategoryFactors.app P).symm ≪≫
    φ.derivedRestrict.mapIso e ≪≫ (derivedRestrictComp φ g k hk).app E

/-- Associativity of the comparisons of derived restrictions: for open immersions
`f : X ⟶ Y`, `g : Y ⟶ Z`, `h : Z ⟶ T`, the comparison `((K|_Z)|_Y)|_X ≅ K|_X` built by first
combining the restrictions along `h` and `g` agrees with the one built by first combining those
along `g` and `f`. -/
theorem derivedRestrictComp_associativity (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (fg : X ⟶ Z)
    (gh : Y ⟶ T) (fgh : X ⟶ T) (w₁ : f ≫ g = fg) (w₂ : g ≫ h = gh) (w₃ : fg ≫ h = fgh)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    [IsOpenImmersion fg] [IsOpenImmersion gh] [IsOpenImmersion fgh] :
    Functor.whiskerRight (derivedRestrictComp g h gh w₂).hom f.derivedRestrict ≫
        (derivedRestrictComp f gh fgh (by rw [← w₃, ← w₂, ← w₁, Category.assoc])).hom =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft h.derivedRestrict (derivedRestrictComp f g fg w₁).hom ≫
          (derivedRestrictComp fg h fgh w₃).hom := by
  simp only [derivedRestrictComp_hom]
  exact Functor.mapDerivedCategoryCompIso_associativity _ _ _ _ _ _ _
    (restrictFunctorComp_associativity f g h fg gh fgh w₁ w₂ w₃)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

open Scheme.Modules

universe w

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- Derived restriction along the identity of `X` is the identity of `D(𝒪_X)`: the natural
isomorphism induced by `Scheme.Modules.restrictFunctorId` followed by Mathlib's
`Functor.mapDerivedCategoryIdIso`. -/
noncomputable def derivedRestrictId : Hom.derivedRestrict (𝟙 X) ≅ 𝟭 _ :=
  NatIso.mapDerivedCategoryToId restrictFunctorId

/-- The comparison `derivedRestrictId` commutes with the shifts of derived categories. -/
instance : NatTrans.CommShift (derivedRestrictId X).hom ℤ := by
  rw [derivedRestrictId]
  infer_instance

/-- On a complex `K`, `derivedRestrictId` is the localization of the termwise identification
`Scheme.Modules.restrictFunctorId` of restriction along the identity, up to the identification of
derived restriction on complexes. -/
lemma derivedRestrictId_hom_app_Q_obj (K : CochainComplex X.Modules ℤ) :
    (derivedRestrictId X).hom.app (Q.obj K) =
      (Modules.restrictFunctor (𝟙 X)).mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((NatTrans.mapHomologicalComplex restrictFunctorId.hom (.up ℤ)).app K ≫
          (Functor.mapHomologicalComplexIdIso _ _).hom.app K) := by
  rw [derivedRestrictId, NatIso.mapDerivedCategoryToId_hom_app_Q_obj]

/-- Restricting a localized complex along the identity into the standard derived category gives
the localization of the same complex in that model. The source can use any derived category
model. -/
noncomputable def derivedRestrictIdObjQObjIsoStandard (K : CochainComplex X.Modules ℤ) :
    (@Hom.derivedRestrict X X (HasDerivedCategory.standard X.Modules)
      ‹HasDerivedCategory.{w} X.Modules› (𝟙 X) inferInstance).obj (Q.obj K) ≅
      (@Q _ _ _ (HasDerivedCategory.standard X.Modules)).obj K := by
  let h := ‹HasDerivedCategory.{w} X.Modules›
  letI := HasDerivedCategory.standard X.Modules
  -- The module categories agree, so explicitly retain the original source localization `h`
  -- when the target localization is the standard model. The localization parameters are unnamed.
  exact (@Functor.mapDerivedCategoryFactors X.Modules _ _ h X.Modules _ _
    (HasDerivedCategory.standard X.Modules) (Modules.restrictFunctor (𝟙 X)) _ _ _).app K ≪≫
    (@Q _ _ _ (HasDerivedCategory.standard X.Modules)).mapIso
      ((NatIso.mapHomologicalComplex restrictFunctorId (.up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ _).app K)

/-- On a module sheaf `M` placed in degree `n`, `derivedRestrictId` is the identification of
`M|_X` with `M` for the identity of `X`, placed in degree `n`. -/
lemma derivedRestrictId_hom_app_singleFunctor_obj (M : X.Modules) (n : ℤ) :
    (derivedRestrictId X).hom.app ((singleFunctor _ n).obj M) =
      ((Modules.restrictFunctor (𝟙 X)).mapDerivedCategorySingleFunctor n).hom.app M ≫
        (singleFunctor _ n).map (restrictFunctorId.hom.app M) := by
  rw [derivedRestrictId, NatIso.mapDerivedCategoryToId_hom_app_singleFunctor_obj]

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
  [HasDerivedCategory.{w₂} Y.Modules] [HasDerivedCategory.{w₃} Z.Modules]

/-- For an open immersion `g : Y ⟶ Z`, the comparison `(K|_Y)|_Y ≅ K|_Y` for `𝟙 Y ≫ g = g` is
induced by the identification `Scheme.derivedRestrictId` of derived restriction along `𝟙 Y`. -/
@[simp]
lemma derivedRestrictComp_id_comp (g : Y ⟶ Z) [IsOpenImmersion g] :
    (derivedRestrictComp (𝟙 Y) g g (Category.id_comp g)).hom =
      Functor.whiskerLeft g.derivedRestrict (derivedRestrictId Y).hom ≫
        (Functor.rightUnitor _).hom := by
  rw [derivedRestrictComp_hom, derivedRestrictId, NatIso.mapDerivedCategoryToId_hom]
  exact Functor.mapDerivedCategoryCompIso_right_unitality _ _ (restrictFunctorComp_id_comp g)

/-- For an open immersion `f : X ⟶ Y`, the comparison `(K|_Y)|_X ≅ K|_X` for `f ≫ 𝟙 Y = f` is
the derived restriction along `f` of the identification `Scheme.derivedRestrictId` of derived
restriction along `𝟙 Y`. -/
@[simp]
lemma derivedRestrictComp_comp_id (f : X ⟶ Y) [IsOpenImmersion f] :
    (derivedRestrictComp f (𝟙 Y) f (Category.comp_id f)).hom =
      Functor.whiskerRight (derivedRestrictId Y).hom f.derivedRestrict ≫
        (Functor.leftUnitor _).hom := by
  rw [derivedRestrictComp_hom, derivedRestrictId, NatIso.mapDerivedCategoryToId_hom]
  exact Functor.mapDerivedCategoryCompIso_left_unitality _ _ (restrictFunctorComp_comp_id f)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} Y.Modules]

/-- Derived restriction along an isomorphism of schemes `e : X ≅ Y` is an equivalence
`D(𝒪_Y) ≌ D(𝒪_X)`, with inverse the derived restriction along `e.inv`: the derived equivalence
`CategoryTheory.Equivalence.mapDerivedCategory` of `Scheme.Modules.restrictEquivalence`. The
functor and inverse of the latter are replaced by the restriction functors they are equal to, so
that those of `derivedRestrictEquivalence e` are the derived restrictions by definition. It is an
abbreviation, so that the shift and triangulated structures of
`CategoryTheory.Equivalence.mapDerivedCategory` apply to it. -/
noncomputable abbrev derivedRestrictEquivalence (e : X ≅ Y) :
    DerivedCategory Y.Modules ≌ DerivedCategory X.Modules :=
  have : (((restrictEquivalence e).changeFunctor
      (eqToIso (restrictEquivalence_functor e))).changeInverse
      (eqToIso (restrictEquivalence_inverse e))).functor.Additive :=
    inferInstanceAs (restrictFunctor e.hom).Additive
  (((restrictEquivalence e).changeFunctor
    (eqToIso (restrictEquivalence_functor e))).changeInverse
    (eqToIso (restrictEquivalence_inverse e))).mapDerivedCategory

/-- The functor of `derivedRestrictEquivalence e` is derived restriction along `e.hom`. -/
lemma derivedRestrictEquivalence_functor (e : X ≅ Y) :
    (derivedRestrictEquivalence e).functor = e.hom.derivedRestrict :=
  (rfl)

/-- The inverse of `derivedRestrictEquivalence e` is derived restriction along `e.inv`. -/
lemma derivedRestrictEquivalence_inverse (e : X ≅ Y) :
    (derivedRestrictEquivalence e).inverse = e.inv.derivedRestrict :=
  (rfl)

/-- Derived restriction along an isomorphism of schemes is an equivalence, the functor of
`Scheme.Modules.derivedRestrictEquivalence`. -/
instance (f : X ⟶ Y) [IsIso f] : f.derivedRestrict.IsEquivalence :=
  (derivedRestrictEquivalence (asIso f)).isEquivalence_functor

/-- The counit of `derivedRestrictEquivalence e` is the comparison of the restriction along `e.inv`
and then `e.hom` with the restriction along the identity. -/
lemma derivedRestrictEquivalence_counitIso (e : X ≅ Y) :
    (derivedRestrictEquivalence e).counitIso =
      e.hom.derivedRestrictComp e.inv (𝟙 X) e.hom_inv_id ≪≫ derivedRestrictId X := by
  -- This module sees the body of `restrictEquivalence e`: its functor and inverse are the
  -- restrictions by definition, so replacing them composes its counit with identities.
  have h : (((restrictEquivalence e).changeFunctor
      (eqToIso (restrictEquivalence_functor e))).changeInverse
      (eqToIso (restrictEquivalence_inverse e))).counitIso = restrictFunctorInvCompHomIso e := by
    ext M : 3
    exact (Category.id_comp _).trans (Category.id_comp _)
  rw [Equivalence.mapDerivedCategory_counitIso, h]
  -- `restrictFunctorInvCompHomIso` is the composite of the three comparisons below.
  change Functor.mapDerivedCategoryCompIso (restrictFunctor e.inv) (restrictFunctor e.hom) ≪≫
    NatIso.mapDerivedCategory ((restrictFunctorComp e.hom e.inv).symm ≪≫
      restrictFunctorCongr e.hom_inv_id ≪≫ restrictFunctorId) ≪≫
    Functor.mapDerivedCategoryIdIso X.Modules = _
  ext K
  simp [Hom.derivedRestrictComp, derivedRestrictId]

/-- The unit of `derivedRestrictEquivalence e` is the inverse of the comparison of the restriction
along `e.hom` and then `e.inv` with the restriction along the identity. -/
lemma derivedRestrictEquivalence_unitIso (e : X ≅ Y) :
    (derivedRestrictEquivalence e).unitIso =
      (e.inv.derivedRestrictComp e.hom (𝟙 Y) e.inv_hom_id ≪≫ derivedRestrictId Y).symm := by
  ext K
  -- The two comparisons of the threefold restriction along `e.hom`, `e.inv`, `e.hom` agree, so
  -- the triangle identity for the counit determines the unit.
  have h : e.hom.derivedRestrict.map
      ((e.inv.derivedRestrictComp e.hom (𝟙 Y) e.inv_hom_id ≪≫ derivedRestrictId Y).hom.app K) =
      (derivedRestrictEquivalence e).counitIso.hom.app (e.hom.derivedRestrict.obj K) := by
    rw [derivedRestrictEquivalence_counitIso]
    simpa using congr_app (Hom.derivedRestrictComp_associativity e.hom e.inv e.hom (𝟙 X) (𝟙 Y)
      e.hom e.hom_inv_id e.inv_hom_id (Category.id_comp _)) K
  refine (Iso.comp_hom_eq_id ((e.inv.derivedRestrictComp e.hom (𝟙 Y) e.inv_hom_id ≪≫
    derivedRestrictId Y).app K)).1 (e.hom.derivedRestrict.map_injective ?_)
  exact (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    (((derivedRestrictEquivalence e).functor_unitIso_comp K).trans
      (CategoryTheory.Functor.map_id _ _).symm))

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Opens

variable {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules] (U : X.Opens) {V : X.Opens}
  [HasDerivedCategory.{w₂} U.toScheme.Modules] [HasDerivedCategory.{w₃} V.toScheme.Modules]
  [HasDerivedCategory.{w₄} (U ⊓ V).toScheme.Modules]

/-- If an object of `D(𝒪_X)` vanishes on `V`, its restriction to `U` vanishes on `U ⊓ V`. -/
theorem isZero_derivedRestrict_derivedRestrict_of_isZero {K : DerivedCategory X.Modules}
    (hK : IsZero (V.ι.derivedRestrict.obj K)) :
    IsZero ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict.obj
      (U.ι.derivedRestrict.obj K)) :=
  ((X.homOfLE (inf_le_right : U ⊓ V ≤ V)).derivedRestrict.map_isZero hK).of_iso
    (((X.homOfLE inf_le_left).derivedRestrictComp U.ι (U ⊓ V).ι (X.homOfLE_ι inf_le_left)).app K ≪≫
      (((X.homOfLE inf_le_right).derivedRestrictComp V.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_right)).app K).symm)

end AlgebraicGeometry.Scheme.Opens

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules] {U V W : X.Opens}
  [HasDerivedCategory.{w₂} U.toScheme.Modules] [HasDerivedCategory.{w₃} V.toScheme.Modules]
  [HasDerivedCategory.{w₄} W.toScheme.Modules]

/-- For nested opens `W ≤ V ≤ U` of a scheme `X` and `K ∈ D(𝒪_X)`, the two comparisons
`((K|_U)|_V)|_W ≅ K|_W` built from `Scheme.Hom.derivedRestrictComp` agree: restricting the
comparison for `V ≤ U` to `W` and then comparing on `W ≤ V`, or first comparing the restrictions
along `W ≤ V ≤ U` and then on `W ≤ U`. -/
theorem derivedRestrictComp_homOfLE_associativity (hWV : W ≤ V) (hVU : V ≤ U)
    (K : DerivedCategory X.Modules) :
    (X.homOfLE hWV).derivedRestrict.map
        (((X.homOfLE hVU).derivedRestrictComp U.ι V.ι (X.homOfLE_ι hVU)).hom.app K) ≫
      ((X.homOfLE hWV).derivedRestrictComp V.ι W.ι (X.homOfLE_ι hWV)).hom.app K =
    ((X.homOfLE hWV).derivedRestrictComp (X.homOfLE hVU) (X.homOfLE (hWV.trans hVU))
        (X.homOfLE_homOfLE hWV hVU)).hom.app (U.ι.derivedRestrict.obj K) ≫
      ((X.homOfLE (hWV.trans hVU)).derivedRestrictComp U.ι W.ι (X.homOfLE_ι _)).hom.app K := by
  simpa using congr_app (Scheme.Hom.derivedRestrictComp_associativity (X.homOfLE hWV)
    (X.homOfLE hVU) U.ι _ _ _ (X.homOfLE_homOfLE hWV hVU) (X.homOfLE_ι hVU) (X.homOfLE_ι _)) K

end TauCeti.AlgebraicGeometry.Coherent
