/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Homology.Functor.Extend

/-!
# The canonical map to `R⁰F` through injective resolutions indexed by `ℤ`

Let `F : C ⥤ D` be an additive functor between abelian categories and `I` an injective resolution
of an object `X` of `C`. Mathlib's `CategoryTheory.InjectiveResolution.cochainComplex` is the
extension by zero of `I` to a complex indexed by `ℤ`, with the quasi-isomorphism
`CategoryTheory.InjectiveResolution.ι'` from `X[0]`. The map `F(X) ⟶ H⁰(F(I))` induced on `H⁰` by
`F` applied to `ι'`, read in the complex `F(I)` indexed by `ℕ`, is Mathlib's canonical map
`F(X) ⟶ R⁰F(X)` computed from `I`
(`CategoryTheory.Functor.singleObjHomologySelfIso_inv_homologyMap_extendHomologyIso_hom`). This is
how the classical derived functor `R⁰F` is compared with complexes indexed by `ℤ`, for instance
with unbounded right derived functors.
-/

public section

noncomputable section

open CategoryTheory

universe v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- On the injective resolution `I` of `X`, the map `F(X) ⟶ H⁰(F(X[0])) ⟶ H⁰(F(I))` induced by the
quasi-isomorphism `X[0] ⟶ I`, read in the complex `F(I)` indexed by `ℕ`, is the canonical map
`F(X) ⟶ R⁰F(X)` computed from `I`. -/
@[reassoc]
lemma singleObjHomologySelfIso_inv_homologyMap_extendHomologyIso_hom {X : C}
    (I : InjectiveResolution X) :
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (F.obj X)).inv ≫
      HomologicalComplex.homologyMap (((F.mapCochainComplexSingleFunctor 0).inv.app X ≫
        (F.mapHomologicalComplex _).map I.ι') ≫
        (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom) 0 ≫
      (((F.mapHomologicalComplex _).obj I.cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).hom =
    I.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ _).hom := by
  have key : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫ I.ι'.f 0 ≫
      (I.cochainComplexXIso 0 0 rfl).hom = I.ι.f 0 := by
    rw [I.ι'_f_zero]
    simp
  -- Both sides factor through the projection from the cycles in degree `0` onto homology, and
  -- the cycles are a subobject of the term in degree `0`.
  rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_hom]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ 0)]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
    HomologicalComplex.extendCyclesIso_hom_iCycles,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles]
  -- `I.cochainComplex` is by definition the extension of `I.cocomplex` along
  -- `ComplexShape.embeddingUpNat`; the rewrites below need `erw` to identify the two.
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    mapHomologicalComplex_map_f, mapHomologicalComplexExtendObjIso_hom_f]
  erw [F.mapHomologicalComplexExtendXIso_hom ComplexShape.embeddingUpNat (K := I.cocomplex)
    (i := 0) (i' := 0) rfl]
  -- Restate the goal through `I.cochainComplexXIso`, which is by definition the identification
  -- `HomologicalComplex.extendXIso` of the extension of `I.cocomplex` produced by the rewrite;
  -- in this form the source of the isomorphism is the degree-`0` term of `I.cochainComplex`.
  change _ ≫ ((((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj X)).hom ≫
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv) ≫
      F.map (I.ι'.f 0)) ≫ F.map (I.cochainComplexXIso 0 0 rfl).hom ≫ _) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    ← F.map_comp, key]

end CategoryTheory.Functor
