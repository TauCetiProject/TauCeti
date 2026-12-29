/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic

/-!
# Right derived functors on derived Hom complexes

Let `F : C ⥤ D` be an `R`-linear functor between abelian `R`-linear categories in which every
cochain complex has a K-injective replacement, and let `RF` be its right derived functor
`CategoryTheory.Functor.rightDerivedFunctor`, computed on K-injective replacements. This file
constructs the map of derived Hom complexes

`TauCeti.derivedHomRightDerivedFunctorMap R F L N : RHom(L, N) ⟶ RHom(RF L, RF N)` in `D(R)`.

On the K-injective replacements `I(L)` and `I(N)` it applies `F` to the `R`-linear Hom complex
`Hom^•(I(L), I(N))`. On `n`-th cohomology it is `g ↦ RF g ≫ (RF N⟦n⟧ ≅ (RF N)⟦n⟧)` for
`g : L ⟶ N⟦n⟧`
(`TauCeti.derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap`), so its composite
with a map `ε : RF N ⟶ M` is an isomorphism as soon as composing `RF g` with `ε⟦n⟧` is a bijection
in every degree (`TauCeti.isIso_derivedHomRightDerivedFunctorMap_comp`).

This applies to an adjunction `RF ⊣ G` between full subcategories `P` of `D(C)` and `P'` of
`D(D)` that are stable under the shifts: `TauCeti.derivedHomAdjunctionIso` is the resulting
isomorphism `RHom(L, G K) ≅ RHom(RF L, K)`, which on cohomology is the adjunction bijection
(`TauCeti.derivedHomHomologyLinearEquiv_derivedHomAdjunctionIso_hom`). For the right adjoint of
total direct image of quasi-coherent complexes on schemes this is global duality
(`AlgebraicGeometry.Scheme.Hom.globalDuality`).

## References

* [Stacks Project, Lemma 48.3.6](https://stacks.math.columbia.edu/tag/0A9Q), of which global
  duality is the form on global sections.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Opposite

namespace TauCeti

universe t t' w' w v u u'

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  {D : Type u'} [Category.{v} D] [Abelian D] [Linear R D]
  [HasKInjectiveResolutions C] [HasKInjectiveResolutions D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

/-- A chain map representing the unit `X ⟶ I(X)` of the K-injective replacement. -/
private def unitLift (X : HomotopyCategory D (.up ℤ)) :
    X.as ⟶ ((kInjectiveReplacement D).obj (Qh.obj X)).as :=
  ((HomotopyCategory.quotient D _).map_surjective
    ((kInjectiveReplacementAdjunction D).unit.app X)).choose

/-- `unitLift X` represents the unit `X ⟶ I(X)` in the homotopy category. -/
private lemma quotient_map_unitLift (X : HomotopyCategory D (.up ℤ)) :
    (HomotopyCategory.quotient D _).map (unitLift X) =
      (kInjectiveReplacementAdjunction D).unit.app X :=
  ((HomotopyCategory.quotient D _).map_surjective _).choose_spec

/-- The chain map `unitLift X` is a quasi-isomorphism. -/
private instance (X : HomotopyCategory D (.up ℤ)) : QuasiIso (unitLift X) :=
  quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app _ (quotient_map_unitLift X)

/-- The shift of `unitLift X` followed by the identification of the shifted K-injective replacement
of `Qh X` with `(Qh X)⟦n⟧` is the commutation of the localization functors with the shift. -/
private lemma Qh_map_shift_unitLift_comp (X : HomotopyCategory D (.up ℤ)) (n : ℤ) :
    Qh.map ((HomotopyCategory.quotient D _).map ((unitLift X)⟦n⟧')) ≫
        (shiftKInjectiveReplacementIso (Qh.obj X) n).hom =
      Qh.map (((HomotopyCategory.quotient D _).commShiftIso n).hom.app X.as) ≫
        (Qh.commShiftIso n).hom.app ((HomotopyCategory.quotient D _).obj X.as) := by
  have h : Qh.map ((HomotopyCategory.quotient D _).map (unitLift X)) ≫
      (kInjectiveReplacementAdjunction D).counit.app (Qh.obj X) = 𝟙 _ := by
    rw [quotient_map_unitLift]
    exact (kInjectiveReplacementAdjunction D).left_triangle_components _
  exact (Qh_map_shift_comp_shiftKInjectiveReplacementIso_hom (M := Qh.obj X) (unitLift X)
    (𝟙 (Qh.obj X)) h n).trans (congrArg (_ ≫ _ ≫ ·) ((shiftFunctor _ n).map_id _) |>.trans
      (congrArg (_ ≫ ·) (Category.comp_id _)))

variable (F : C ⥤ D) [F.Additive] [F.Linear R]

omit [HasKInjectiveResolutions C] [HasKInjectiveResolutions D] [HasDerivedCategory.{t} C]
  [HasDerivedCategory.{t'} D] [HasDerivedCategory.{w'} (ModuleCat.{v} R)] in
/-- If precomposing a class `y` with `f` gives the image under `F` of a class `w`, postcomposed
with `g`, then the same holds for the morphisms of the homotopy category they represent. -/
private lemma quotient_map_comp_linearHomComplexHomologyLinearEquiv {K L : CochainComplex C ℤ}
    {K' L' : CochainComplex D ℤ} (f : (F.mapHomologicalComplex _).obj K ⟶ K')
    (g : (F.mapHomologicalComplex _).obj L ⟶ L') {n : ℤ}
    (w : (CochainComplex.linearHomComplex R K L).homology n)
    (y : (CochainComplex.linearHomComplex R K' L').homology n)
    (h : (HomologicalComplex.homologyMap (linearHomComplexPrecomp R f L') n).hom y =
      (HomologicalComplex.homologyMap (linearHomComplexPostcomp R _ g) n).hom
        ((HomologicalComplex.homologyMap (linearHomComplexMap R F K L) n).hom w)) :
    (HomotopyCategory.quotient D _).map f ≫ linearHomComplexHomologyLinearEquiv R K' L' n y =
      (F.mapHomotopyCategory _).map (linearHomComplexHomologyLinearEquiv R K L n w) ≫
        (HomotopyCategory.quotient D _).map ((F.mapCochainComplexShiftIso n).hom.app L) ≫
          (HomotopyCategory.quotient D _).map (g⟦n⟧') := by
  rw [← linearHomComplexHomologyLinearEquiv_homologyMap_precomp, h,
    linearHomComplexHomologyLinearEquiv_homologyMap_postcomp,
    linearHomComplexHomologyLinearEquiv_homologyMap_linearHomComplexMap, Category.assoc]

private lemma Qh_map_unit_app (X : HomotopyCategory D (.up ℤ)) :
    ((asIso (kInjectiveReplacementAdjunction D).counit).app (Qh.obj X)).inv =
      Qh.map ((kInjectiveReplacementAdjunction D).unit.app X) := by
  rw [← cancel_mono ((asIso (kInjectiveReplacementAdjunction D).counit).app (Qh.obj X)).hom,
    Iso.inv_hom_id]
  exact ((kInjectiveReplacementAdjunction D).left_triangle_components X).symm

private lemma derivedHomHomologyLinearEquiv_comp_map (L N : DerivedCategory C) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (Qh.obj ((HomotopyCategory.quotient _ _).obj
      (CochainComplex.linearHomComplex R ((kInjectiveReplacement C).obj L).as
        ((kInjectiveReplacement C).obj N).as)))) :
    derivedHomHomologyLinearEquiv R _ _ n
      (((homologyFunctor _ n).map ((derivedHomObjIsoOfQuasiIso R _
        (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))).inv.app
          (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N))))).hom
        (((homologyFunctor _ n).map (Qh.map ((HomotopyCategory.quotient _ _).map
          (linearHomComplexMap R F ((kInjectiveReplacement C).obj L).as
            ((kInjectiveReplacement C).obj N).as ≫
          linearHomComplexPostcomp R _ (unitLift ((F.mapHomotopyCategory _).obj
            ((kInjectiveReplacement C).obj N))))))).hom z)) =
      Qh.map ((F.mapHomotopyCategory _).map (linearHomComplexHomologyLinearEquiv R
          ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj N).as n
            (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom z)) ≫
        (HomotopyCategory.quotient D _).map
          ((F.mapCochainComplexShiftIso n).hom.app ((kInjectiveReplacement C).obj N).as) ≫
        ((HomotopyCategory.quotient D _).commShiftIso n).hom.app
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
        (Qh.commShiftIso n).hom.app ((F.mapHomotopyCategory _).obj
          ((kInjectiveReplacement C).obj N)) := by
  generalize hx : ((homologyFunctor _ n).map (Qh.map ((HomotopyCategory.quotient _ _).map
      (linearHomComplexMap R F ((kInjectiveReplacement C).obj L).as
        ((kInjectiveReplacement C).obj N).as ≫
      linearHomComplexPostcomp R _ (unitLift ((F.mapHomotopyCategory _).obj
        ((kInjectiveReplacement C).obj N))))))).hom z = x
  generalize hy : ((homologyFunctor _ n).map ((derivedHomObjIsoOfQuasiIso R _
      (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))).inv.app
        (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N))))).hom x = y
  have hx' : ((homologyFunctor _ n).map ((derivedHomObjIsoOfQuasiIso R _
      (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))).hom.app
        (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N))))).hom y = x := by
    rw [← hy]
    have h := ((homologyFunctor (ModuleCat.{v} R) n).mapIso ((derivedHomObjIsoOfQuasiIso R _
      (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))).app
        (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N))))).inv_hom_id
    exact congr(ModuleCat.Hom.hom $h x)
  rw [derivedHomObjIsoOfQuasiIso_hom_app] at hx'
  have h1 := homologyQhIso_hom_naturality_apply (linearHomComplexPrecomp R
    (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))
      ((kInjectiveReplacement D).obj
        (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N)))).as) n y
  have h2 := homologyQhIso_hom_naturality_apply (linearHomComplexMap R F
    ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj N).as ≫
      linearHomComplexPostcomp R _ (unitLift ((F.mapHomotopyCategory _).obj
        ((kInjectiveReplacement C).obj N)))) n z
  erw [hx] at h2
  erw [hx', h2, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h1
  have h3 : (HomologicalComplex.homologyMap (linearHomComplexPrecomp R
      (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))
      ((kInjectiveReplacement D).obj
        (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N)))).as) n).hom
        (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom y) =
      (HomologicalComplex.homologyMap (linearHomComplexPostcomp R _ (unitLift
        ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N)))) n).hom
        ((HomologicalComplex.homologyMap (linearHomComplexMap R F
          ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj N).as) n).hom
          (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom z)) :=
    h1.symm
  have hb := quotient_map_comp_linearHomComplexHomologyLinearEquiv R F
    (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))
    (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N))) _ _ h3
  rw [derivedHomHomologyLinearEquiv_apply, Qh_map_unit_app, ← quotient_map_unitLift,
    ← Qh.map_comp, hb]
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) (Qh_map_shift_unitLift_comp _ n)

/-- The right derived functor `RF` sends `L` to the image of the complex `F(I(L))`, where `I(L)` is
the K-injective replacement of `L`: the comparison `F(I(L)) ⟶ RF(I(L))` is invertible on
K-injective complexes. -/
private def objIso (L : DerivedCategory C) :
    F.rightDerivedFunctor.obj L ≅
      Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)) :=
  F.rightDerivedFunctor.mapIso ((asIso (kInjectiveReplacementAdjunction C).counit).app L).symm ≪≫
    (asIso (F.rightDerivedFunctorUnith.app ((kInjectiveReplacement C).obj L))).symm

/-- The map `RHom(L, N) ⟶ Hom^•(F(I(L)), I(F(I(N))))` applying `F` to the Hom complex of the
K-injective replacements `I(L)` and `I(N)` of `L` and `N`. -/
private def auxMap₁ (L N : DerivedCategory C) :
    ((derivedHom R C).obj (op L)).obj N ⟶
      Qh.obj ((HomotopyCategory.quotient _ _).obj (CochainComplex.linearHomComplex R
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)
        ((kInjectiveReplacement D).obj
          (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N)))).as)) :=
  Qh.map ((HomotopyCategory.quotient _ _).map
    (linearHomComplexMap R F ((kInjectiveReplacement C).obj L).as
        ((kInjectiveReplacement C).obj N).as ≫
      linearHomComplexPostcomp R _ (unitLift ((F.mapHomotopyCategory _).obj
        ((kInjectiveReplacement C).obj N)))))

/-- The identification of `Hom^•(F(I(L)), I(F(I(N))))` with `RHom(F(I(L)), F(I(N)))`, through the
quasi-isomorphism from `F(I(L))` to its K-injective replacement. -/
private def auxMap₂ (L N : DerivedCategory C) :
    Qh.obj ((HomotopyCategory.quotient _ _).obj (CochainComplex.linearHomComplex R
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)
        ((kInjectiveReplacement D).obj
          (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N)))).as)) ⟶
      ((derivedHom R D).obj (op (Qh.obj ((F.mapHomotopyCategory _).obj
        ((kInjectiveReplacement C).obj L))))).obj
          (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N))) :=
  (derivedHomObjIsoOfQuasiIso R _
    (unitLift ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj L)))).inv.app
      (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N)))

/-- The map `RHom(L, N) ⟶ RHom(F(I(L)), F(I(N)))` induced by `F` on the Hom complex of the
K-injective replacements `I(L)` and `I(N)`. -/
private def auxMap (L N : DerivedCategory C) :
    ((derivedHom R C).obj (op L)).obj N ⟶
      ((derivedHom R D).obj (op (Qh.obj ((F.mapHomotopyCategory _).obj
        ((kInjectiveReplacement C).obj L))))).obj
          (Qh.obj ((F.mapHomotopyCategory _).obj ((kInjectiveReplacement C).obj N))) :=
  auxMap₁ R F L N ≫ auxMap₂ R F L N

private lemma derivedHomHomologyLinearEquiv_auxMap (L N : DerivedCategory C) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj N)) :
    derivedHomHomologyLinearEquiv R _ _ n (((homologyFunctor _ n).map (auxMap R F L N)).hom z) =
      Qh.map ((F.mapHomotopyCategory _).map (linearHomComplexHomologyLinearEquiv R
          ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj N).as n
            (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom z)) ≫
        (HomotopyCategory.quotient D _).map
          ((F.mapCochainComplexShiftIso n).hom.app ((kInjectiveReplacement C).obj N).as) ≫
        ((HomotopyCategory.quotient D _).commShiftIso n).hom.app
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
        (Qh.commShiftIso n).hom.app ((F.mapHomotopyCategory _).obj
          ((kInjectiveReplacement C).obj N)) := by
  rw [auxMap, Functor.map_comp, ModuleCat.comp_apply]
  exact derivedHomHomologyLinearEquiv_comp_map R F L N n z

/-- The map `RHom(L, N) ⟶ RHom(RF L, RF N)` induced by the right derived functor `RF` of an
`R`-linear functor `F`. On the K-injective replacements `I(L)` and `I(N)` it applies `F` to the
`R`-linear Hom complex, `Hom^•(I(L), I(N)) ⟶ Hom^•(F(I(L)), F(I(N)))`, and identifies the target
with `RHom(RF L, RF N)` through `RF L ≅ F(I(L))` and `RF N ≅ F(I(N))`. -/
def derivedHomRightDerivedFunctorMap (L N : DerivedCategory C) :
    ((derivedHom R C).obj (op L)).obj N ⟶
      ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L))).obj
        (F.rightDerivedFunctor.obj N) :=
  auxMap R F L N ≫ ((derivedHom R D).map (objIso F L).hom.op).app _ ≫
    ((derivedHom R D).obj _).map (objIso F N).inv

omit [HasKInjectiveResolutions C] [HasKInjectiveResolutions D] [HasDerivedCategory.{t} C]
  [HasDerivedCategory.{t'} D] in
private lemma shift_comm_mapHomotopyCategory (J : CochainComplex C ℤ) (n : ℤ) :
    (HomotopyCategory.quotient D _).map ((F.mapCochainComplexShiftIso n).hom.app J) ≫
        ((HomotopyCategory.quotient D _).commShiftIso n).hom.app
          ((F.mapHomologicalComplex _).obj J) =
      (F.mapHomotopyCategory _).map (((HomotopyCategory.quotient C _).commShiftIso n).hom.app J) ≫
        ((F.mapHomotopyCategory _).commShiftIso n).hom.app
          ((HomotopyCategory.quotient C _).obj J) := by
  have h := NatTrans.shift_app_comm (F.mapHomotopyCategoryFactors (.up ℤ)).hom n J
  simp only [Functor.commShiftIso_comp_hom_app, Functor.mapHomotopyCategoryFactors_hom_app,
    CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h.symm.trans (Category.comp_id _)

omit [HasKInjectiveResolutions D] in
private lemma shift_comm_objIso (N : DerivedCategory C) (n : ℤ) :
    Qh.map ((HomotopyCategory.quotient D _).map
        ((F.mapCochainComplexShiftIso n).hom.app ((kInjectiveReplacement C).obj N).as) ≫
      ((HomotopyCategory.quotient D _).commShiftIso n).hom.app
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
      (Qh.commShiftIso n).hom.app ((F.mapHomotopyCategory _).obj
        ((kInjectiveReplacement C).obj N)) ≫ (objIso F N).inv⟦n⟧' =
    F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C _).obj
        (((kInjectiveReplacement C).obj N).as⟦n⟧)) ≫
      F.rightDerivedFunctor.map (shiftKInjectiveReplacementIso N n).hom ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N := by
  have hc : F.rightDerivedFunctorUnith.app (((kInjectiveReplacement C).obj N)⟦n⟧) ≫
      F.rightDerivedFunctor.map ((Qh.commShiftIso n).hom.app ((kInjectiveReplacement C).obj N)) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app (Qh.obj ((kInjectiveReplacement C).obj N)) =
      Qh.map (((F.mapHomotopyCategory _).commShiftIso n).hom.app
          ((kInjectiveReplacement C).obj N)) ≫
        (Qh.commShiftIso n).hom.app ((F.mapHomotopyCategory _).obj
          ((kInjectiveReplacement C).obj N)) ≫
        (F.rightDerivedFunctorUnith.app ((kInjectiveReplacement C).obj N))⟦n⟧' := by
    have h := NatTrans.shift_app_comm F.rightDerivedFunctorUnith n ((kInjectiveReplacement C).obj N)
    simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
    exact h.symm
  have hu : F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C _).obj
        (((kInjectiveReplacement C).obj N).as⟦n⟧)) ≫
      F.rightDerivedFunctor.map (Qh.map (((HomotopyCategory.quotient C _).commShiftIso n).hom.app
        ((kInjectiveReplacement C).obj N).as)) =
      Qh.map ((F.mapHomotopyCategory _).map
          (((HomotopyCategory.quotient C _).commShiftIso n).hom.app
            ((kInjectiveReplacement C).obj N).as)) ≫
        F.rightDerivedFunctorUnith.app (((kInjectiveReplacement C).obj N)⟦n⟧) :=
    (F.rightDerivedFunctorUnith.naturality _).symm
  have hnat : F.rightDerivedFunctor.map (((kInjectiveReplacementAdjunction C).counit.app N :
        Qh.obj ((kInjectiveReplacement C).obj N) ⟶ N)⟦n⟧') ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N =
      (F.rightDerivedFunctor.commShiftIso n).hom.app (Qh.obj ((kInjectiveReplacement C).obj N)) ≫
        (F.rightDerivedFunctor.map ((kInjectiveReplacementAdjunction C).counit.app N))⟦n⟧' :=
    F.rightDerivedFunctor.commShiftIso_hom_naturality _ n
  rw [shift_comm_mapHomotopyCategory, shiftKInjectiveReplacementIso_hom]
  simp only [objIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom, asIso_hom,
    Functor.map_comp, Category.assoc]
  rw [hnat, reassoc_of% hu, reassoc_of% hc]
  rfl

omit [HasKInjectiveResolutions D] in
private lemma objIso_hom_comp (L N : DerivedCategory C) (n : ℤ)
    (a : (HomotopyCategory.quotient C _).obj ((kInjectiveReplacement C).obj L).as ⟶
      (HomotopyCategory.quotient C _).obj (((kInjectiveReplacement C).obj N).as⟦n⟧)) :
    ((objIso F L).hom ≫ Qh.map ((F.mapHomotopyCategory _).map a ≫
        (HomotopyCategory.quotient D _).map
          ((F.mapCochainComplexShiftIso n).hom.app ((kInjectiveReplacement C).obj N).as) ≫
        ((HomotopyCategory.quotient D _).commShiftIso n).hom.app
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
        (Qh.commShiftIso n).hom.app ((F.mapHomotopyCategory _).obj
          ((kInjectiveReplacement C).obj N))) ≫ (objIso F N).inv⟦n⟧' =
      F.rightDerivedFunctor.map ((((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫
        Qh.map a) ≫ (shiftKInjectiveReplacementIso N n).hom) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N := by
  have h₁ : F.rightDerivedFunctor.map
      (((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫ Qh.map a) =
        (objIso F L).hom ≫ Qh.map ((F.mapHomotopyCategory _).map a) ≫
          F.rightDerivedFunctorUnith.app _ := by
    have h := F.rightDerivedFunctorUnith.naturality a
    simp only [Functor.comp_map] at h
    simp only [objIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, asIso_inv,
      Functor.map_comp, Category.assoc, h]
    exact congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _).symm
  rw [F.rightDerivedFunctor.map_comp (_ ≫ _), h₁]
  simp only [Functor.map_comp, Category.assoc]
  rw [← shift_comm_objIso]
  simp only [Functor.map_comp, Category.assoc]

/-- The `n`-th cohomology of `derivedHomRightDerivedFunctorMap`: under the identifications of
`Hⁿ RHom(L, N)` with `L ⟶ N⟦n⟧` and of `Hⁿ RHom(RF L, RF N)` with `RF L ⟶ (RF N)⟦n⟧`
(`TauCeti.derivedHomHomologyLinearEquiv`), it sends `g` to `RF g` followed by the commutation of
`RF` with the shift. -/
theorem derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap
    (L N : DerivedCategory C) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj N)) :
    derivedHomHomologyLinearEquiv R _ _ n
        (((homologyFunctor _ n).map (derivedHomRightDerivedFunctorMap R F L N)).hom z) =
      F.rightDerivedFunctor.map (derivedHomHomologyLinearEquiv R L N n z) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N := by
  rw [derivedHomRightDerivedFunctorMap, Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply,
    ModuleCat.comp_apply, derivedHomHomologyLinearEquiv_naturality_right,
    derivedHomHomologyLinearEquiv_naturality_left, derivedHomHomologyLinearEquiv_auxMap,
    derivedHomHomologyLinearEquiv_apply]
  exact objIso_hom_comp F L N n _

/-- Let `ε : RF N ⟶ M` be such that, for every `n`, composing `RF g` for `g : L ⟶ N⟦n⟧` with
`ε⟦n⟧` is a bijection `(L ⟶ N⟦n⟧) ≃ (RF L ⟶ M⟦n⟧)`. Then the map `RHom(L, N) ⟶ RHom(RF L, M)`
obtained from `derivedHomRightDerivedFunctorMap` by composing with `ε` is an isomorphism. -/
theorem isIso_derivedHomRightDerivedFunctorMap_comp {L N : DerivedCategory C}
    {M : DerivedCategory D} (ε : F.rightDerivedFunctor.obj N ⟶ M)
    (hε : ∀ n : ℤ, Function.Bijective fun g : L ⟶ N⟦n⟧ ↦
      F.rightDerivedFunctor.map g ≫ (F.rightDerivedFunctor.commShiftIso n).hom.app N ≫ ε⟦n⟧') :
    IsIso (derivedHomRightDerivedFunctorMap R F L N ≫
      ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L))).map ε) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  rw [ConcreteCategory.isIso_iff_bijective]
  have h : ⇑(derivedHomHomologyLinearEquiv R _ _ n) ∘
      ((homologyFunctor _ n).map (derivedHomRightDerivedFunctorMap R F L N ≫
        ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L))).map ε)) =
      (fun g : L ⟶ N⟦n⟧ ↦ F.rightDerivedFunctor.map g ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N ≫ ε⟦n⟧') ∘
        ⇑(derivedHomHomologyLinearEquiv R L N n) := by
    ext z
    simp only [Function.comp_apply, Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp,
      derivedHomHomologyLinearEquiv_naturality_right,
      derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap, Category.assoc]
  have hb := (hε n).comp (derivedHomHomologyLinearEquiv R L N n).bijective
  rw [← h] at hb
  exact (Function.Bijective.of_comp_iff' (derivedHomHomologyLinearEquiv R _ _ n).bijective _).1 hb

section Adjunction

variable {P : ObjectProperty (DerivedCategory C)} {P' : ObjectProperty (DerivedCategory D)}
  [P.IsStableUnderShift ℤ] [P'.IsStableUnderShift ℤ]
  {hF : ∀ X : P.FullSubcategory, P' (F.rightDerivedFunctor.obj X.obj)}
  {G : P'.FullSubcategory ⥤ P.FullSubcategory}
  (adj : P'.lift (P.ι ⋙ F.rightDerivedFunctor) hF ⊣ G)

omit [HasKInjectiveResolutions D] in
@[reassoc]
private lemma ι_map_commShiftIso_lift (X : P.FullSubcategory) (n : ℤ) :
    P'.ι.map (((P'.lift (P.ι ⋙ F.rightDerivedFunctor) hF).commShiftIso n).hom.app X) ≫
        (P'.ι.commShiftIso n).hom.app ((P'.lift (P.ι ⋙ F.rightDerivedFunctor) hF).obj X) =
      F.rightDerivedFunctor.map ((P.ι.commShiftIso n).hom.app X) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app X.obj := by
  have h := NatTrans.shift_app_comm (P'.liftCompιIso (P.ι ⋙ F.rightDerivedFunctor) hF).hom n X
  simp only [Functor.commShiftIso_comp_hom_app, ObjectProperty.liftCompιIso,
    Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact (Category.comp_id _).symm.trans h

omit [HasKInjectiveResolutions D] in
/-- For an adjunction `RF ⊣ G` between full subcategories of the derived categories that are stable
under the shifts, composing `RF g` for `g : L ⟶ (G K)⟦n⟧` with the counit at `K`, shifted by `n`,
is a bijection `(L ⟶ (G K)⟦n⟧) ≃ (RF L ⟶ K⟦n⟧)` of morphisms in the ambient derived categories. -/
theorem bijective_rightDerivedFunctor_map_comp_counit (L : P.FullSubcategory)
    (K : P'.FullSubcategory) (n : ℤ) :
    Function.Bijective fun g : L.obj ⟶ (G.obj K).obj⟦n⟧ ↦ F.rightDerivedFunctor.map g ≫
      (F.rightDerivedFunctor.commShiftIso n).hom.app _ ≫ (P'.ι.map (adj.counit.app K))⟦n⟧' := by
  -- The right adjoint `G` commutes with the shift, compatibly with the adjunction, because the
  -- left adjoint does.
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  let F' := P'.lift (P.ι ⋙ F.rightDerivedFunctor) hF
  have h₁ : Function.Bijective fun g : L ⟶ (G.obj K)⟦n⟧ ↦
      F'.map g ≫ (F'.commShiftIso n).hom.app (G.obj K) ≫ (adj.counit.app K)⟦n⟧' := by
    have e : (fun g : L ⟶ (G.obj K)⟦n⟧ ↦
        F'.map g ≫ (F'.commShiftIso n).hom.app (G.obj K) ≫ (adj.counit.app K)⟦n⟧') =
        (adj.homEquiv _ _).symm ∘ fun g ↦ g ≫ (G.commShiftIso n).inv.app K := by
      funext g
      have h := adj.commShiftIso_hom_app_counit_app_shift ℤ n K
      simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
      simp only [Function.comp_apply, Adjunction.homEquiv_counit, Functor.map_comp,
        Category.assoc, ← h, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    rw [e]
    refine (adj.homEquiv _ _).symm.bijective.comp
      (Function.bijective_iff_has_inverse.2 ⟨fun g ↦ g ≫ (G.commShiftIso n).hom.app K, ?_, ?_⟩)
    · intro g
      simp
    · intro g
      simp
  have hpost {X Y Z : DerivedCategory C} (e : Y ≅ Z) :
      Function.Bijective fun g : X ⟶ Y ↦ g ≫ e.hom :=
    Function.bijective_iff_has_inverse.2 ⟨(· ≫ e.inv), fun g ↦ by simp, fun g ↦ by simp⟩
  have hpost' {X Y Z : DerivedCategory D} (e : Y ≅ Z) :
      Function.Bijective fun g : X ⟶ Y ↦ g ≫ e.hom :=
    Function.bijective_iff_has_inverse.2 ⟨(· ≫ e.inv), fun g ↦ by simp, fun g ↦ by simp⟩
  have hL := (hpost ((P.ι.commShiftIso n).app (G.obj K))).comp
    (P.fullyFaithfulι.map_bijective L ((G.obj K)⟦n⟧))
  have hR := (hpost' ((P'.ι.commShiftIso n).app K)).comp
    (P'.fullyFaithfulι.map_bijective (F'.obj L) (K⟦n⟧))
  have hR' : Function.Bijective fun g : L ⟶ (G.obj K)⟦n⟧ ↦
      (P'.ι.map (F'.map g ≫ (F'.commShiftIso n).hom.app (G.obj K) ≫ (adj.counit.app K)⟦n⟧') ≫
        (P'.ι.commShiftIso n).hom.app K : F.rightDerivedFunctor.obj L.obj ⟶ K.obj⟦n⟧) :=
    hR.comp h₁
  refine (Function.Bijective.of_comp_iff _ hL).1 ?_
  have key : ((fun g : L.obj ⟶ (G.obj K).obj⟦n⟧ ↦ F.rightDerivedFunctor.map g ≫
      (F.rightDerivedFunctor.commShiftIso n).hom.app _ ≫ (P'.ι.map (adj.counit.app K))⟦n⟧') ∘
        ((fun g ↦ g ≫ ((P.ι.commShiftIso n).app (G.obj K)).hom) ∘ P.ι.map)) =
      fun g : L ⟶ (G.obj K)⟦n⟧ ↦
        (P'.ι.map (F'.map g ≫ (F'.commShiftIso n).hom.app (G.obj K) ≫ (adj.counit.app K)⟦n⟧') ≫
          (P'.ι.commShiftIso n).hom.app K : F.rightDerivedFunctor.obj L.obj ⟶ K.obj⟦n⟧) := by
    funext g
    simp only [Function.comp_apply, Functor.map_comp, Category.assoc, Iso.app_hom]
    have hn := P'.ι.commShiftIso_hom_naturality (adj.counit.app K) n
    have hc := ι_map_commShiftIso_lift_assoc (hF := hF) F (G.obj K) n
      ((P'.ι.map (adj.counit.app K))⟦n⟧')
    exact ((congrArg (_ ≫ _ ≫ ·) hn).trans (congrArg (_ ≫ ·) hc)).symm
  exact (congrArg Function.Bijective key).mpr hR'

/-- **The derived Hom complexes of an adjunction `RF ⊣ G`.** For an adjunction between full
subcategories of the derived categories that are stable under the shifts, whose left adjoint is the right derived functor `RF`
of an `R`-linear functor `F`, `RHom(L, G K) ≅ RHom(RF L, K)` in `D(R)`. The isomorphism is
`derivedHomRightDerivedFunctorMap` followed by the counit `RF (G K) ⟶ K`; on cohomology it is the
adjunction bijection `(L ⟶ (G K)⟦n⟧) ≃ (RF L ⟶ K⟦n⟧)`
(`TauCeti.derivedHomHomologyLinearEquiv_derivedHomAdjunctionIso_hom`). -/
def derivedHomAdjunctionIso (L : P.FullSubcategory) (K : P'.FullSubcategory) :
    ((derivedHom R C).obj (op L.obj)).obj (G.obj K).obj ≅
      ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L.obj))).obj K.obj :=
  have := isIso_derivedHomRightDerivedFunctorMap_comp R F
    (L := L.obj) (N := (G.obj K).obj) (M := K.obj) (P'.ι.map (adj.counit.app K))
    (bijective_rightDerivedFunctor_map_comp_counit F adj L K)
  asIso (derivedHomRightDerivedFunctorMap R F L.obj (G.obj K).obj ≫
    ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L.obj))).map
      (P'.ι.map (adj.counit.app K)))

/-- The isomorphism `RHom(L, G K) ≅ RHom(RF L, K)` is `derivedHomRightDerivedFunctorMap` followed
by the counit of the adjunction. -/
lemma derivedHomAdjunctionIso_hom (L : P.FullSubcategory) (K : P'.FullSubcategory) :
    (derivedHomAdjunctionIso R F adj L K).hom =
      derivedHomRightDerivedFunctorMap R F L.obj (G.obj K).obj ≫
        ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L.obj))).map
          (P'.ι.map (adj.counit.app K)) :=
  (rfl)

/-- On `n`-th cohomology, `RHom(L, G K) ≅ RHom(RF L, K)` sends `g : L ⟶ (G K)⟦n⟧` to `RF g`
followed by the commutation of `RF` with the shift and the shifted counit `RF (G K)⟦n⟧ ⟶ K⟦n⟧`. -/
theorem derivedHomHomologyLinearEquiv_derivedHomAdjunctionIso_hom (L : P.FullSubcategory)
    (K : P'.FullSubcategory) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj
      (((derivedHom R C).obj (op L.obj)).obj (G.obj K).obj)) :
    derivedHomHomologyLinearEquiv R _ _ n
        (((homologyFunctor _ n).map (derivedHomAdjunctionIso R F adj L K).hom).hom z) =
      F.rightDerivedFunctor.map (derivedHomHomologyLinearEquiv R _ _ n z) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app _ ≫ (P'.ι.map (adj.counit.app K))⟦n⟧' := by
  rw [derivedHomAdjunctionIso_hom, Functor.map_comp, ModuleCat.comp_apply,
    derivedHomHomologyLinearEquiv_naturality_right,
    derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap, Category.assoc]

end Adjunction

end TauCeti
