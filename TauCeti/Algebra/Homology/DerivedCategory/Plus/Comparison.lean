/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.Algebra.Homology.CochainComplex.Plus.InjectiveResolution
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.RightDerived

import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Comparison theorems for bounded-below right derived functors

This file proves two comparison theorems for Mathlib's bounded-below right derived functor
`F.rightDerivedFunctorPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D`:

* **Exact-functor comparison:** for any natural isomorphism `e : F₁ ⋙ V ≅ U ⋙ F₂` with `U` and
  `V` exact, there is a canonical shift-compatible comparison natural transformation
  `F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus ⟶
    U.mapDerivedCategoryPlus ⋙ F₂.rightDerivedFunctorPlus`
  (`CategoryTheory.Functor.rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom`), characterized
  via the derived units. Whenever the derived unit `F₂.rightDerivedFunctorPlusUnit` is an
  isomorphism on `U`-images of bounded-below complexes of injectives (which holds, in particular,
  whenever `U` sends injective objects into an `F₂`-adapted class via
  `CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app_mapCochainComplexPlus_of_adapted`),
  this transformation is an isomorphism
  (`CategoryTheory.Functor.rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso`), inducing the
  cohomology comparison `CategoryTheory.Functor.rightDerivedFunctorPlusCompHomologyCompIso`.
* **Degree-zero recovery:** on complexes concentrated in degree `0`,
  `DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D n`
  is naturally isomorphic to `F.rightDerived n` for every `n : ℕ`
  (`CategoryTheory.Functor.singleFunctorZeroCompRightDerivedFunctorPlusCompHomologyIso`),
  compatibly with any injective resolution, and vanishes in negative degrees
  (`CategoryTheory.Functor.isZero_homology_rightDerivedFunctorPlus_singleFunctor_zero_of_neg`).

## References

* The Stacks Project, Derived Categories, §13.15–§13.16 (tags 05T8, 015E).
* M. Kashiwara, P. Schapira, *Categories and Sheaves*, Grundlehren 332, Springer, 2006, §13.3.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

/-! ### Exact-functor comparison for `rightDerivedFunctorPlus` -/

section ExactComparison

/-- If `P` is an `F₂`-adapted class in `C₂` and `U : C₁ ⥤ C₂` sends injective objects of `C₁` into
`P`, then `F₂.rightDerivedFunctorPlusUnit` is an isomorphism on `U`-images of bounded-below
complexes of injective objects of `C₁`. -/
lemma isIso_rightDerivedFunctorPlusUnit_app_mapCochainComplexPlus_of_adapted
    {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁]
    {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂] [EnoughInjectives C₂]
    {D₂ : Type*} [Category* D₂] [Abelian D₂] [HasDerivedCategory D₂]
    (F₂ : C₂ ⥤ D₂) [F₂.Additive] (U : C₁ ⥤ C₂) [U.PreservesZeroMorphisms]
    (P : ObjectProperty C₂) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ S : ShortComplex C₂, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hF₂ : ∀ S : ShortComplex C₂, S.ShortExact → P S.X₁ → P S.X₂ → (S.map F₂).ShortExact)
    (hinj : ∀ Y : C₂, Injective Y → P Y)
    (hU : ∀ Y : C₁, Injective Y → P (U.obj Y)) :
    ∀ I : CochainComplex.Plus (InjectiveObject C₁),
      IsIso (F₂.rightDerivedFunctorPlusUnit.app
        (U.mapCochainComplexPlus.obj ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj I))) :=
  fun I ↦ F₂.isIso_rightDerivedFunctorPlusUnit_app P hP hF₂ hinj _ fun n ↦
    hU _ (I.obj.X n).property

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  [EnoughInjectives C₁]
  {D₁ : Type u₂} [Category.{v₂} D₁] [Abelian D₁] [HasDerivedCategory.{w₂} D₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂] [EnoughInjectives C₂]
  {D₂ : Type*} [Category* D₂] [Abelian D₂] [HasDerivedCategory D₂]
  (F₁ : C₁ ⥤ D₁) [F₁.Additive] (F₂ : C₂ ⥤ D₂) [F₂.Additive]
  (U : C₁ ⥤ C₂) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (V : D₁ ⥤ D₂) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (e : F₁ ⋙ V ≅ U ⋙ F₂)

/-- Derived unit for `F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus`. -/
private def rightDerivedCompUnit₁ :
    (F₁.mapCochainComplexPlus ⋙ V.mapCochainComplexPlus) ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus :=
  (Functor.associator _ _ _).hom ≫
    whiskerLeft F₁.mapCochainComplexPlus V.mapDerivedCategoryPlusFactors.inv ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight F₁.rightDerivedFunctorPlusUnit V.mapDerivedCategoryPlus ≫
    (Functor.associator _ _ _).hom

private lemma rightDerivedCompUnit₁_app (K : CochainComplex.Plus C₁) :
    (rightDerivedCompUnit₁ F₁ V).app K =
      V.mapDerivedCategoryPlusFactors.inv.app (F₁.mapCochainComplexPlus.obj K) ≫
        V.mapDerivedCategoryPlus.map (F₁.rightDerivedFunctorPlusUnit.app K) := by
  dsimp [rightDerivedCompUnit₁]
  simp

private instance : NatTrans.CommShift (rightDerivedCompUnit₁ F₁ V) ℤ := by
  dsimp [rightDerivedCompUnit₁]
  infer_instance

omit [HasDerivedCategory C₁] [EnoughInjectives C₁] in
private lemma localizerMorphism_derives_comp :
    (CochainComplex.Plus.localizerMorphism C₁).Derives
      (F₁.mapCochainComplexPlus ⋙ V.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _
    (Functor.isoWhiskerLeft (CochainComplex.Plus.localizerMorphism C₁).functor
      (Functor.isoWhiskerLeft F₁.mapCochainComplexPlus V.mapDerivedCategoryPlusFactors))).1
    ((CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F₁).comp
      V.mapDerivedCategoryPlus)

private lemma isRightDerivedFunctor_comp₁ :
    (F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (rightDerivedCompUnit₁ F₁ V) (CochainComplex.Plus.quasiIso C₁) :=
  (localizerMorphism_derives_comp F₁ V).isRightDerivedFunctor_of_isIso _ fun I ↦ by
    dsimp [rightDerivedCompUnit₁]
    infer_instance

private def rightDerivedCompIso :
    U.mapCochainComplexPlus ⋙ F₂.mapCochainComplexPlus ≅
      F₁.mapCochainComplexPlus ⋙ V.mapCochainComplexPlus :=
  U.mapCochainComplexPlusCompIso F₂ ≪≫
    asIso e.inv.mapCochainComplexPlus ≪≫
    (F₁.mapCochainComplexPlusCompIso V).symm

private instance : NatTrans.CommShift (rightDerivedCompIso F₁ F₂ U V e).hom ℤ := by
  have : NatTrans.CommShift (U.mapCochainComplexPlusCompIso F₂).hom ℤ := inferInstance
  have : NatTrans.CommShift e.inv.mapCochainComplexPlus ℤ := inferInstance
  have : NatTrans.CommShift (F₁.mapCochainComplexPlusCompIso V).inv ℤ := inferInstance
  -- Unfold `rightDerivedCompIso` and `asIso` to expose the `CommShift`-compatible components.
  dsimp [rightDerivedCompIso]
  infer_instance

/-- **Canonical comparison transformation for bounded-below right derived functors.**
For any `e : F₁ ⋙ V ≅ U ⋙ F₂` with `U` and `V` exact, there is a canonical shift-compatible
natural transformation `RF₁⁺ ⋙ V⁺ ⟶ U⁺ ⋙ RF₂⁺`. -/
def rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom :
    F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus ⟶
      U.mapDerivedCategoryPlus ⋙ F₂.rightDerivedFunctorPlus :=
  have := isRightDerivedFunctor_comp₁ F₁ V
  Functor.natTransOfIsRightDerivedFunctorComp (rightDerivedCompIso F₁ F₂ U V e)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C₁)
    U.mapDerivedCategoryPlusFactors.inv
    F₂.rightDerivedFunctorPlusUnit
    (rightDerivedCompUnit₁ F₁ V)

instance : NatTrans.CommShift
    (rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e) ℤ := by
  have := isRightDerivedFunctor_comp₁ F₁ V
  -- `rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom` wraps
  -- `Functor.natTransOfIsRightDerivedFunctorComp`; unfold it inside its defining module so
  -- Mathlib's `RightDerivedCompositionCommShift` instance applies.
  dsimp [rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom]
  infer_instance

/-- Universal-property characterization of `rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom`:
it intertwines `F₁.rightDerivedFunctorPlusUnit` and `F₂.rightDerivedFunctorPlusUnit` along
`e : F₁ ⋙ V ≅ U ⋙ F₂`. -/
@[reassoc]
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom_fac_app
    (K : CochainComplex.Plus C₁) :
    V.mapDerivedCategoryPlus.map (F₁.rightDerivedFunctorPlusUnit.app K) ≫
        (rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e).app
          (DerivedCategory.Plus.Q.obj K) =
      V.mapDerivedCategoryPlusFactors.hom.app (F₁.mapCochainComplexPlus.obj K) ≫
        DerivedCategory.Plus.Q.map
          ((F₁.mapCochainComplexPlusCompIso V).hom.app K ≫
            e.hom.mapCochainComplexPlus.app K ≫
            (U.mapCochainComplexPlusCompIso F₂).inv.app K) ≫
        F₂.rightDerivedFunctorPlusUnit.app (U.mapCochainComplexPlus.obj K) ≫
        F₂.rightDerivedFunctorPlus.map (U.mapDerivedCategoryPlusFactors.inv.app K) := by
  have := isRightDerivedFunctor_comp₁ F₁ V
  have h := Functor.comp_natTransOfIsRightDerivedFunctorComp_app
    (rightDerivedCompIso F₁ F₂ U V e)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C₁)
    U.mapDerivedCategoryPlusFactors.inv
    F₂.rightDerivedFunctorPlusUnit
    (rightDerivedCompUnit₁ F₁ V) K
  rw [rightDerivedCompUnit₁_app, Category.assoc] at h
  rw [← cancel_epi (V.mapDerivedCategoryPlusFactors.inv.app (F₁.mapCochainComplexPlus.obj K)),
    Iso.inv_hom_id_app_assoc]
  simpa [rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom, rightDerivedCompIso] using h

variable
  (hU : ∀ I : CochainComplex.Plus (InjectiveObject C₁),
    IsIso (F₂.rightDerivedFunctorPlusUnit.app
      (U.mapCochainComplexPlus.obj ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj I))))

include hU in
/-- If `F₂.rightDerivedFunctorPlusUnit` is an isomorphism on `U`-images of bounded-below
complexes of injectives, the canonical comparison transformation
`rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom` is an isomorphism. -/
lemma isIso_rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom :
    IsIso (rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e) := by
  have := isRightDerivedFunctor_comp₁ F₁ V
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨b, hb⟩ := X.property
  have : X.IsGE b := (X.isGE_ι_obj_iff b).1 hb
  obtain ⟨I, _, ⟨iso⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X b
  have hiso : IsIso ((rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e).app
      (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj I))) :=
    Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
      (rightDerivedCompIso F₁ F₂ U V e)
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso C₁)
      U.mapDerivedCategoryPlusFactors.inv
      F₂.rightDerivedFunctorPlusUnit
      (rightDerivedCompUnit₁ F₁ V)
      ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj I)
      (by dsimp [rightDerivedCompUnit₁]; infer_instance)
      inferInstance
      (hU I)
  exact (NatTrans.isIso_app_iff_of_iso _ iso).1 hiso

include hU in
/-- **Exact-functor comparison for bounded-below right derived functors.**
If `F₁ ⋙ V ≅ U ⋙ F₂` with `U` and `V` exact and `F₂.rightDerivedFunctorPlusUnit` is an
isomorphism on `U`-images of bounded-below complexes of injectives (for instance, whenever `U` sends
injectives into an `F₂`-adapted class), then `RF₁⁺ ⋙ V⁺ ≅ U⁺ ⋙ RF₂⁺` canonically and
compatibly with shifts. -/
def rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso :
    F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus ≅
      U.mapDerivedCategoryPlus ⋙ F₂.rightDerivedFunctorPlus :=
  have := isIso_rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e hU
  asIso (rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e)

include hU in
/-- The forward morphism of `rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso` is
`rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom`. -/
@[simp]
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom :
    (rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso F₁ F₂ U V e hU).hom =
      rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e :=
  by simp [rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso]

include hU in
/-- Universal-property characterization of `rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso`:
it intertwines `F₁.rightDerivedFunctorPlusUnit` and `F₂.rightDerivedFunctorPlusUnit` along
`e : F₁ ⋙ V ≅ U ⋙ F₂`. -/
@[reassoc]
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom_fac_app
    (K : CochainComplex.Plus C₁) :
    V.mapDerivedCategoryPlus.map (F₁.rightDerivedFunctorPlusUnit.app K) ≫
        (rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso F₁ F₂ U V e hU).hom.app
          (DerivedCategory.Plus.Q.obj K) =
      V.mapDerivedCategoryPlusFactors.hom.app (F₁.mapCochainComplexPlus.obj K) ≫
        DerivedCategory.Plus.Q.map
          ((F₁.mapCochainComplexPlusCompIso V).hom.app K ≫
            e.hom.mapCochainComplexPlus.app K ≫
            (U.mapCochainComplexPlusCompIso F₂).inv.app K) ≫
        F₂.rightDerivedFunctorPlusUnit.app (U.mapCochainComplexPlus.obj K) ≫
        F₂.rightDerivedFunctorPlus.map (U.mapDerivedCategoryPlusFactors.inv.app K) := by
  rw [rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom,
    rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom_fac_app]

include hU in
instance : NatTrans.CommShift
    (rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso F₁ F₂ U V e hU).hom ℤ := by
  rw [rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom]
  infer_instance

include hU in
/-- Cohomology-level comparison for `rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso`:
`Hᵐ(RF₁⁺(-)) ⋙ V ≅ U⁺ ⋙ Hᵐ(RF₂⁺(-))`. -/
def rightDerivedFunctorPlusCompHomologyCompIso (m : ℤ) :
    (F₁.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D₁ m) ⋙ V ≅
      U.mapDerivedCategoryPlus ⋙ F₂.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D₂ m :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft F₁.rightDerivedFunctorPlus
      (V.mapDerivedCategoryPlusCompHomologyFunctorIso m).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight
      (rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso F₁ F₂ U V e hU)
      (DerivedCategory.Plus.homologyFunctor D₂ m) ≪≫
    Functor.associator _ _ _

include hU in
/-- Component formula for `rightDerivedFunctorPlusCompHomologyCompIso`. -/
@[reassoc]
lemma rightDerivedFunctorPlusCompHomologyCompIso_hom_app (m : ℤ)
    (X : DerivedCategory.Plus C₁) :
    (rightDerivedFunctorPlusCompHomologyCompIso F₁ F₂ U V e hU m).hom.app X =
      (V.mapDerivedCategoryPlusCompHomologyFunctorIso m).inv.app
          (F₁.rightDerivedFunctorPlus.obj X) ≫
        (DerivedCategory.Plus.homologyFunctor D₂ m).map
          ((rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso F₁ F₂ U V e hU).hom.app X) := by
  dsimp only [rightDerivedFunctorPlusCompHomologyCompIso]
  simp

end ExactComparison

/-! ### Degree-zero recovery of classical right derived functors -/

section DegreeZero

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive]

/-- Component isomorphism identifying `Hⁿ(RF⁺(X[0]))` with `(F.rightDerived n).obj X` via any
injective resolution `I` of `X`. -/
private def degreeZeroComponent (n : ℕ) (X : C) (I : InjectiveResolution X) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≅
      (F.rightDerived n).obj X :=
  (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
      (F.rightDerivedFunctorPlus.mapIso
        ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).app X)) ≪≫
    F.rightDerivedFunctorPlusHomologyObjIsoOfResolution I.ιPlus (n : ℤ) ≪≫
    I.cochainComplexPlusHomologyIso F n ≪≫
    (I.isoRightDerivedObj F n).symm

private lemma degreeZeroComponent_hom (n : ℕ) (X : C) (I : InjectiveResolution X) :
    (degreeZeroComponent F n X I).hom =
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map
            ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).hom.app X)) ≫
        (F.rightDerivedFunctorPlusHomologyObjIsoOfResolution I.ιPlus (n : ℤ)).hom ≫
        (I.cochainComplexPlusHomologyIso F n).hom ≫
        (I.isoRightDerivedObj F n).inv :=
  rfl

/-- Naturality of `degreeZeroComponent` for any morphism `f : X ⟶ Y` and any choices of injective
resolutions `IX` and `IY`. -/
private lemma degreeZeroComponent_hom_naturality (n : ℕ) {X Y : C} (f : X ⟶ Y)
    (IX : InjectiveResolution X) (IY : InjectiveResolution Y) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) ≫
        (degreeZeroComponent F n Y IY).hom =
      (degreeZeroComponent F n X IX).hom ≫ (F.rightDerived n).map f := by
  let φ : IX.Hom IY f :=
    ⟨InjectiveResolution.desc f IY IX,
      (InjectiveResolution.desc_commutes_zero f IY IX).trans (by simp)⟩
  have h1 := congrArg (fun g ↦ (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
      (F.rightDerivedFunctorPlus.map g))
    ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).hom.naturality f)
  simp only [Functor.comp_map, Functor.map_comp] at h1
  have h2 := F.rightDerivedFunctorPlusHomologyObjIsoOfResolution_hom_naturality
    IX.ιPlus IY.ιPlus
    ((TauCeti.CochainComplex.Plus.singleFunctor C 0).map f)
    φ.cochainComplexPlusMap
    (congrArg DerivedCategory.Plus.Q.map φ.ιPlus_naturality) (n : ℤ)
  have h3 := φ.cochainComplexPlusHomologyIso_hom_naturality F n
  have h4 := (InjectiveResolution.isoRightDerivedObj_inv_naturality f IX IY φ.hom
    (InjectiveResolution.desc_commutes_zero f IY IX) F n).symm
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h4
  rw [degreeZeroComponent_hom, degreeZeroComponent_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- **Degree-zero complexes recover classical right derived functors.** For every `n : ℕ`,
`DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
  DerivedCategory.Plus.homologyFunctor D n`
is naturally isomorphic to `F.rightDerived n`. -/
def singleFunctorZeroCompRightDerivedFunctorPlusCompHomologyIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D (n : ℤ) ≅
      F.rightDerived n :=
  NatIso.ofComponents
    (fun X ↦ degreeZeroComponent F n X (injectiveResolution X))
    (fun f ↦ degreeZeroComponent_hom_naturality F n f
      (injectiveResolution _) (injectiveResolution _))

/-- On any object `X : C`, `singleFunctorZeroCompRightDerivedFunctorPlusCompHomologyIso` is
computed by any injective resolution `I : InjectiveResolution X`, compatibly with
`I.isoRightDerivedObj F n`, `F.rightDerivedFunctorPlusHomologyObjIsoOfResolution`, and
`I.cochainComplexPlusHomologyIso`. -/
@[reassoc]
lemma singleFunctorZeroCompRightDerivedFunctorPlusCompHomologyIso_hom_app_comp_isoRightDerivedObj
    (n : ℕ) (X : C) (I : InjectiveResolution X) :
    (F.singleFunctorZeroCompRightDerivedFunctorPlusCompHomologyIso n).hom.app X ≫
        (I.isoRightDerivedObj F n).hom =
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map
            ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).hom.app X)) ≫
        (F.rightDerivedFunctorPlusHomologyObjIsoOfResolution I.ιPlus (n : ℤ)).hom ≫
        (I.cochainComplexPlusHomologyIso F n).hom := by
  have h := degreeZeroComponent_hom_naturality F n (𝟙 X) (injectiveResolution X) I
  simp only [Functor.map_id, Category.id_comp, Category.comp_id] at h
  dsimp only [singleFunctorZeroCompRightDerivedFunctorPlusCompHomologyIso,
    NatIso.ofComponents_hom_app]
  rw [← h, degreeZeroComponent_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Derived cohomology of a degree-zero complex vanishes in negative degrees. -/
theorem isZero_homology_rightDerivedFunctorPlus_singleFunctor_zero_of_neg
    (X : C) (m : ℤ) (hm : m < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D m).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X))) :=
  DerivedCategory.Plus.isZero_homology_of_isGE _ 0 m hm

end DegreeZero

end CategoryTheory.Functor
