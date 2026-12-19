/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.CoextendScalars
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.ModuleCat.KInjective
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Derived coextension of scalars and its counit

Restriction of scalars along a ring homomorphism `f : R →+* S` is exact. On the unbounded
derived categories of modules, it has a right adjoint given by total right derived coextension
of scalars. Coextension sends a K-injective replacement `I` to `Hom_R(S, I)` degreewise. The
counit is induced by evaluating at `1` on each term of the replacement.

When `S` is projective over `R`, coextension is exact, so the replacement is unnecessary.
-/

public section

open CategoryTheory Limits DerivedCategory

universe u v w w'

namespace ModuleCat

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

/-- The cochain counit is evaluation at `1` in each degree. -/
lemma restrictCoextendScalarsAdj_counit_app_f_apply
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ)
    (g : (coextendScalars.{u, u, max u v} f).obj (K.X i)) :
    (((restrictCoextendScalarsAdj.{v, u, u} f).mapHomologicalComplex (.up ℤ)).counit.app K).f i g =
      CoextendScalars.equiv f (K.X i) g (1 : S) := by
  rw [Adjunction.mapHomologicalComplex_counit_app_f]
  rfl

/-- Coextension along a projective ring extension preserves finite colimits. -/
theorem coextendScalars_preservesFiniteColimits_of_projective
    (hf : letI := f.toModule; Module.Projective R S) :
    PreservesFiniteColimits (coextendScalars.{u, u, max u v} f) :=
  ((coextendScalars.{u, u, max u v} f).preservesFiniteColimits_iff_forall_exact_map_and_epi).2
    fun _ h ↦
    ⟨(coextendScalars_map_shortExact f hf h).exact, (coextendScalars_map_shortExact f hf h).epi_g⟩

variable [HasDerivedCategory.{w} (ModuleCat.{max u v} S)]
  [HasDerivedCategory.{w'} (ModuleCat.{max u v} R)]

/-- Derived restriction of scalars is left adjoint to total right derived coextension. -/
noncomputable def derivedRestrictCoextendScalarsAdj :
    (restrictScalars.{max u v} f).mapDerivedCategory ⊣
      (coextendScalars.{u, u, max u v} f).rightDerivedFunctor :=
  (restrictCoextendScalarsAdj.{v, u, u} f).mapDerivedCategoryAdjunction

/-- After the comparison from degreewise coextension, the derived counit is evaluation at `1`
on the homotopy category. -/
@[reassoc]
lemma derivedRestrictCoextendScalarsAdj_counit_fac_app
    (K : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)) :
    (restrictScalars.{max u v} f).mapDerivedCategory.map
        ((coextendScalars.{u, u, max u v} f).rightDerivedFunctorUnith.app K) ≫
        (derivedRestrictCoextendScalarsAdj f).counit.app (Qh.obj K) =
      (restrictScalars.{max u v} f).mapDerivedCategoryFactorsh.hom.app
          (((coextendScalars.{u, u, max u v} f).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map
          (((restrictCoextendScalarsAdj.{v, u, u} f).mapHomotopyCategory (.up ℤ)).counit.app K) :=
  (restrictCoextendScalarsAdj.{v, u, u} f).mapDerivedCategoryAdjunction_counit_fac_app K

/-- On a K-injective representative, after the comparison isomorphism, the derived counit
is the image of evaluation at `1`. -/
@[reassoc]
lemma derivedRestrictCoextendScalarsAdj_counit_app_of_isKInjective
    (K : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)) [CochainComplex.IsKInjective K.as] :
    (derivedRestrictCoextendScalarsAdj f).counit.app (Qh.obj K) =
      (restrictScalars.{max u v} f).mapDerivedCategory.map
        (inv ((coextendScalars.{u, u, max u v} f).rightDerivedFunctorUnith.app K)) ≫
        (restrictScalars.{max u v} f).mapDerivedCategoryFactorsh.hom.app
          (((coextendScalars.{u, u, max u v} f).mapHomotopyCategory (.up ℤ)).obj K) ≫
          Qh.map
            (((restrictCoextendScalarsAdj.{v, u, u} f).mapHomotopyCategory (.up ℤ)).counit.app
              K) := by
  rw [← derivedRestrictCoextendScalarsAdj_counit_fac_app f K, ← Functor.map_comp_assoc,
    IsIso.inv_hom_id, (restrictScalars.{max u v} f).mapDerivedCategory.map_id, Category.id_comp]

/-- For a projective ring extension, the counit can be computed degreewise on every complex. -/
@[reassoc]
lemma derivedRestrictCoextendScalarsAdj_counit_app_of_projective
    (hf : letI := f.toModule; Module.Projective R S)
    (K : HomotopyCategory (ModuleCat.{max u v} R) (.up ℤ)) :
    letI := coextendScalars_preservesFiniteColimits_of_projective f hf
    (derivedRestrictCoextendScalarsAdj f).counit.app (Qh.obj K) =
      (restrictScalars.{max u v} f).mapDerivedCategory.map
        ((coextendScalars.{u, u, max u v} f).rightDerivedFunctorIsoMapDerivedCategory.hom.app
          (Qh.obj K) ≫ (coextendScalars.{u, u, max u v} f).mapDerivedCategoryFactorsh.hom.app K) ≫
        (restrictScalars.{max u v} f).mapDerivedCategoryFactorsh.hom.app
          (((coextendScalars.{u, u, max u v} f).mapHomotopyCategory (.up ℤ)).obj K) ≫
          Qh.map
            (((restrictCoextendScalarsAdj.{v, u, u} f).mapHomotopyCategory (.up ℤ)).counit.app
              K) := by
  let := coextendScalars_preservesFiniteColimits_of_projective f hf
  let η := (coextendScalars.{u, u, max u v} f).rightDerivedFunctorUnith.app K
  have he :=
    (coextendScalars.{u, u, max u v} f).comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app K
  let e := (coextendScalars.{u, u, max u v} f).rightDerivedFunctorIsoMapDerivedCategory.hom.app
    (Qh.obj K)
  have h : IsIso (η ≫ e) := by
    dsimp only [η, e]
    rw [he]
    infer_instance
  have hη : IsIso η := IsIso.of_isIso_comp_right η e
  apply (cancel_epi ((restrictScalars.{max u v} f).mapDerivedCategory.map η)).1
  rw [derivedRestrictCoextendScalarsAdj_counit_fac_app f K]
  rw [← Functor.map_comp_assoc]
  dsimp only [η]
  simp only [← Category.assoc, he, Iso.inv_hom_id_app,
    (restrictScalars.{max u v} f).mapDerivedCategory.map_id, Category.id_comp]

/-- On a K-injective complex `I`, the counit at its derived object is the localized
cochain map given by evaluation at `1`, after the two functor comparison isomorphisms. -/
lemma derivedRestrictCoextendScalarsAdj_counit_app_Q_obj
    (I : CochainComplex (ModuleCat.{max u v} R) ℤ)
    [I.IsKInjective] :
    (derivedRestrictCoextendScalarsAdj f).counit.app (Q.obj I) =
      (restrictScalars.{max u v} f).mapDerivedCategory.map
        ((coextendScalars.{u, u, max u v} f).rightDerivedFunctorObjIso I).hom ≫
        (restrictScalars.{max u v} f).mapDerivedCategoryFactors.hom.app
          (((coextendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj I) ≫
          Q.map
            (((restrictCoextendScalarsAdj.{v, u, u} f).mapHomologicalComplex (.up ℤ)).counit.app
              I) := by
  let K := (HomotopyCategory.quotient (ModuleCat.{max u v} R) (.up ℤ)).obj I
  have : CochainComplex.IsKInjective K.as := ‹I.IsKInjective›
  let i := (quotientCompQhIso (ModuleCat.{max u v} R)).app I
  let J := ((coextendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj I
  let ε := ((restrictCoextendScalarsAdj.{v, u, u} f).mapHomologicalComplex (.up ℤ)).counit.app I
  have h := (derivedRestrictCoextendScalarsAdj f).counit.naturality i.hom
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_map] at h
  have hq := (quotientCompQhIso (ModuleCat.{max u v} R)).hom.naturality ε
  simp only [Functor.comp_map] at hq
  apply (cancel_epi ((restrictScalars.{max u v} f).mapDerivedCategory.map
    ((coextendScalars.{u, u, max u v} f).rightDerivedFunctor.map i.hom))).1
  rw [h]
  -- The source of the quotient comparison is the image of `K`.
  have hK := derivedRestrictCoextendScalarsAdj_counit_app_of_isKInjective f K
  dsimp only [K] at hK
  rw [hK]
  simp only [Functor.rightDerivedFunctorObjIso_hom, Functor.map_comp, Category.assoc]
  rw [← (restrictScalars.{max u v} f).mapDerivedCategory.map_comp_assoc,
    ← (coextendScalars.{u, u, max u v} f).rightDerivedFunctor.map_comp,
    Iso.hom_inv_id, (coextendScalars.{u, u, max u v} f).rightDerivedFunctor.map_id,
    (restrictScalars.{max u v} f).mapDerivedCategory.map_id, Category.id_comp]
  rw [Adjunction.mapHomotopyCategory_counit_app]
  have hr := (coextendScalars.{u, u, max u v} f).mapHomotopyCategoryFactors_hom_app I
  have hr' : (((coextendScalars.{u, u, max u v} f).mapHomotopyCategoryFactors (.up ℤ)).app I).hom =
      𝟙 _ := hr
  rw [hr']
  erw [(Qh (C := ModuleCat.{max u v} S)).map_id,
    (restrictScalars.{max u v} f).mapDerivedCategory.map_id, Category.id_comp]
  have hl := ((restrictScalars.{max u v} f).mapHomotopyCategoryFactors (.up ℤ)).inv_hom_id_app J
  simp only [Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id] at hl
  have hc := (restrictScalars.{max u v} f).mapDerivedCategoryFactorsh_hom_app J
  erw [hl, (Qh (C := ModuleCat.{max u v} R)).map_id, Category.comp_id] at hc
  erw [hc]
  simp only [Category.assoc]
  erw [hq, Iso.inv_hom_id_app_assoc]
  rfl

end ModuleCat
