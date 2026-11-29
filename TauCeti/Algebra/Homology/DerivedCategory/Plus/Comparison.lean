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
  (`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso`),
  compatibly with any injective resolution and `F.toRightDerivedZero`.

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

private lemma isRightDerivedFunctor_comp₁ :
    (F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (rightDerivedCompUnit₁ F₁ V) (CochainComplex.Plus.quasiIso C₁) := by
  have :
      (F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus).IsRightDerivedFunctor
        (Functor.whiskerRight F₁.rightDerivedFunctorPlusUnit V.mapDerivedCategoryPlus ≫
          (Functor.associator DerivedCategory.Plus.Q F₁.rightDerivedFunctorPlus
            V.mapDerivedCategoryPlus).hom)
        (CochainComplex.Plus.quasiIso C₁) :=
    (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
      F₁).isRightDerivedFunctor_comp F₁.rightDerivedFunctorPlusUnit V.mapDerivedCategoryPlus
  have :
      (F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus).IsLeftKanExtension
        (Functor.whiskerRight F₁.rightDerivedFunctorPlusUnit V.mapDerivedCategoryPlus ≫
          (Functor.associator DerivedCategory.Plus.Q F₁.rightDerivedFunctorPlus
            V.mapDerivedCategoryPlus).hom) := by
    rwa [← Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ _
      (CochainComplex.Plus.quasiIso C₁)]
  let e :
      (F₁.mapCochainComplexPlus ⋙ V.mapCochainComplexPlus) ⋙ DerivedCategory.Plus.Q ≅
        (F₁.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ V.mapDerivedCategoryPlus :=
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft F₁.mapCochainComplexPlus V.mapDerivedCategoryPlusFactors.symm ≪≫
      (Functor.associator _ _ _).symm
  have hunit :
      rightDerivedCompUnit₁ F₁ V =
        e.hom ≫
          (Functor.whiskerRight F₁.rightDerivedFunctorPlusUnit V.mapDerivedCategoryPlus ≫
            (Functor.associator DerivedCategory.Plus.Q F₁.rightDerivedFunctorPlus
              V.mapDerivedCategoryPlus).hom) := by
    dsimp [rightDerivedCompUnit₁, e]
    simp only [Category.assoc]
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension, hunit]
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

/-- Uniqueness of `rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom`: any natural
transformation satisfying the same componentwise unit factorization equation equals it. -/
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom_unique
    (φ : F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus ⟶
      U.mapDerivedCategoryPlus ⋙ F₂.rightDerivedFunctorPlus)
    (hφ : ∀ K : CochainComplex.Plus C₁,
      V.mapDerivedCategoryPlus.map (F₁.rightDerivedFunctorPlusUnit.app K) ≫
          φ.app (DerivedCategory.Plus.Q.obj K) =
        V.mapDerivedCategoryPlusFactors.hom.app (F₁.mapCochainComplexPlus.obj K) ≫
          DerivedCategory.Plus.Q.map
            ((F₁.mapCochainComplexPlusCompIso V).hom.app K ≫
              e.hom.mapCochainComplexPlus.app K ≫
              (U.mapCochainComplexPlusCompIso F₂).inv.app K) ≫
          F₂.rightDerivedFunctorPlusUnit.app (U.mapCochainComplexPlus.obj K) ≫
          F₂.rightDerivedFunctorPlus.map (U.mapDerivedCategoryPlusFactors.inv.app K)) :
    φ = rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom F₁ F₂ U V e := by
  have := isRightDerivedFunctor_comp₁ F₁ V
  refine Functor.rightDerived_ext (F₁.rightDerivedFunctorPlus ⋙ V.mapDerivedCategoryPlus)
    (rightDerivedCompUnit₁ F₁ V) (CochainComplex.Plus.quasiIso C₁)
    (U.mapDerivedCategoryPlus ⋙ F₂.rightDerivedFunctorPlus) _ _ ?_
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, rightDerivedCompUnit₁_app, Category.assoc]
  rw [hφ K, ← rightDerivedFunctorPlusCompMapDerivedCategoryPlusHom_fac_app F₁ F₂ U V e K]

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
  rw [(CochainComplex.Plus.localizerMorphism C₁).isIso_iff_of_hasRightResolutions
    DerivedCategory.Plus.Q]
  intro I
  exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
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
def rightDerivedFunctorPlusHomologyIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D (n : ℤ) ≅
      F.rightDerived n :=
  NatIso.ofComponents
    (fun X ↦ degreeZeroComponent F n X (injectiveResolution X))
    (fun f ↦ degreeZeroComponent_hom_naturality F n f
      (injectiveResolution _) (injectiveResolution _))

/-- On any object `X : C`, `rightDerivedFunctorPlusHomologyIso` is computed by any injective
resolution `I : InjectiveResolution X`, compatibly with `I.isoRightDerivedObj F n`,
`F.rightDerivedFunctorPlusHomologyObjIsoOfResolution`, and `I.cochainComplexPlusHomologyIso`. -/
@[reassoc]
lemma rightDerivedFunctorPlusHomologyIso_hom_app_comp_isoRightDerivedObj
    (n : ℕ) (X : C) (I : InjectiveResolution X) :
    (F.rightDerivedFunctorPlusHomologyIso n).hom.app X ≫
        (I.isoRightDerivedObj F n).hom =
      (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
          (F.rightDerivedFunctorPlus.map
            ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).hom.app X)) ≫
        (F.rightDerivedFunctorPlusHomologyObjIsoOfResolution I.ιPlus (n : ℤ)).hom ≫
        (I.cochainComplexPlusHomologyIso F n).hom := by
  have h := degreeZeroComponent_hom_naturality F n (𝟙 X) (injectiveResolution X) I
  simp only [Functor.map_id, Category.id_comp, Category.comp_id] at h
  dsimp only [rightDerivedFunctorPlusHomologyIso, NatIso.ofComponents_hom_app]
  rw [← h, degreeZeroComponent_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [HasDerivedCategory C] [EnoughInjectives C] [HasDerivedCategory D] in
/-- Degree-0 component of the composite comparison chain map from `(F.obj X)[0]` to
`(F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex` extended to `ℤ`. -/
private lemma singleMapHomologicalComplex_inv_comp_ι'_f_zero
    (X : C) (I : InjectiveResolution X) :
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X ≫
      ((F.mapHomologicalComplex (.up ℤ)).map I.ι' :
        (HomologicalComplex.single C (.up ℤ) 0 ⋙ F.mapHomologicalComplex (.up ℤ)).obj X ⟶
          (F.mapHomologicalComplex (.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat)) ≫
      (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj X)).hom ≫
        F.map (I.ι.f 0) ≫
        (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat
          (by simp : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ))).inv := by
  have hι'0 :
      (F.map (I.ι'.f 0) :
        F.obj ((HomologicalComplex.single C (.up ℤ) 0).obj X |>.X 0) ⟶
          F.obj ((I.cocomplex.extend ComplexShape.embeddingUpNat).X 0)) =
      F.map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫
        I.ι.f 0 ≫
        (HomologicalComplex.extendXIso I.cocomplex ComplexShape.embeddingUpNat
          (by simp : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ))).inv) :=
    congrArg F.map I.ι'_f_zero
  calc
    _ = ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X).f 0 ≫
          (F.map (I.ι'.f 0) :
            F.obj ((HomologicalComplex.single C (.up ℤ) 0).obj X |>.X 0) ⟶
              F.obj ((I.cocomplex.extend ComplexShape.embeddingUpNat).X 0)) ≫
          ((F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat
            I.cocomplex).hom).f 0 :=
      -- Unfold `HomologicalComplex.comp_f`, `Functor.mapHomologicalComplex_map_f`, and
      -- `InjectiveResolution.cochainComplex` (`I.cocomplex.extend ComplexShape.embeddingUpNat`).
      rfl
    _ = _ := by
      rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, hι'0,
        Functor.mapHomologicalComplexExtendObjIso_hom_f,
        Functor.mapHomologicalComplexExtendXIso_hom _ _
          (by simp : ComplexShape.embeddingUpNat.f 0 = (0 : ℤ))]
      simp only [Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        Category.comp_id]

omit [HasDerivedCategory C] [EnoughInjectives C] [HasDerivedCategory D] in
/-- Collapse the three degree-0 `homologyMap` factors appearing in
`homologyMap_ι'_comp_extendHomologyIso_hom` into a single `homologyMap` (reassociated). -/
private lemma homologyMap_singleMap_inv_comp_ι'_comp_extend_assoc
    (X : C) (I : InjectiveResolution X) {Z : D}
    (h : (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
      ComplexShape.embeddingUpNat).homology 0 ⟶ Z) :
    HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X) (0 : ℤ) ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.ι') (0 : ℤ) ≫
      HomologicalComplex.homologyMap
        (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom
        (0 : ℤ) ≫ h =
      HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X ≫
          ((F.mapHomologicalComplex (.up ℤ)).map I.ι' :
            (HomologicalComplex.single C (.up ℤ) 0 ⋙
              F.mapHomologicalComplex (.up ℤ)).obj X ⟶
              (F.mapHomologicalComplex (.up ℤ)).obj
                (I.cocomplex.extend ComplexShape.embeddingUpNat)) ≫
          (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom)
        (0 : ℤ) ≫ h := by
  have h1 :
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.ι') (0 : ℤ) ≫
        HomologicalComplex.homologyMap
          (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom
          (0 : ℤ) ≫ h =
      HomologicalComplex.homologyMap
        (((F.mapHomologicalComplex (.up ℤ)).map I.ι' : _ ⟶
          (F.mapHomologicalComplex (.up ℤ)).obj
            (I.cocomplex.extend ComplexShape.embeddingUpNat)) ≫
          (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom)
        (0 : ℤ) ≫ h :=
    (HomologicalComplex.homologyMap_comp_assoc
      ((F.mapHomologicalComplex (.up ℤ)).map I.ι' : _ ⟶
        (F.mapHomologicalComplex (.up ℤ)).obj
          (I.cocomplex.extend ComplexShape.embeddingUpNat))
      (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom
      (0 : ℤ) h).symm
  rw [h1, ← HomologicalComplex.homologyMap_comp_assoc]

omit [HasDerivedCategory C] [EnoughInjectives C] [HasDerivedCategory D] in
private lemma homologyMap_ι'_comp_extendHomologyIso_hom (X : C) (I : InjectiveResolution X) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map I.ι') (0 : ℤ) ≫
        HomologicalComplex.homologyMap
          (F.mapHomologicalComplexExtendObjIso ComplexShape.embeddingUpNat I.cocomplex).hom
          (0 : ℤ) ≫
        (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso
          ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom =
      HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) (0 : ℤ) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj X)).hom ≫
        I.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ _).hom := by
  -- Step 1: cancel the epi
  -- `(singleObjHomologySelfIso ...).inv ≫ homologyMap (singleMapHomologicalComplex ...).inv`
  -- on the left; on the RHS this collapses to `I.toRightDerivedZero' F ≫ isoHomologyπ₀.hom`.
  rw [← cancel_epi ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj X)).inv ≫
    HomologicalComplex.homologyMap
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X) (0 : ℤ))]
  have hrhs :
      ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj X)).inv ≫
          HomologicalComplex.homologyMap
            ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X)
            (0 : ℤ)) ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) (0 : ℤ) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj X)).hom ≫
        I.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ _).hom =
      I.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ _).hom := by
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc,
      Iso.inv_hom_id_app, HomologicalComplex.homologyMap_id, Category.id_comp,
      Iso.inv_hom_id_assoc]
  rw [hrhs]
  -- Step 2: collapse the three `homologyMap`s on the LHS and reduce to a comparison of cycles.
  simp only [Category.assoc]
  rw [F.homologyMap_singleMap_inv_comp_ι'_comp_extend_assoc X I,
    ← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ,
    Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_extendHomologyIso_hom, HomologicalComplex.isoHomologyπ_hom,
    ← Category.assoc, ← Category.assoc]
  refine congrArg
    (· ≫ ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homologyπ 0) ?_
  -- Step 3: cancel `iCycles` and evaluate at degree `0`.
  rw [← cancel_mono (HomologicalComplex.iCycles _ _),
    InjectiveResolution.toRightDerivedZero'_comp_iCycles]
  simp only [Category.assoc, HomologicalComplex.extendCyclesIso_hom_iCycles,
    HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
    F.singleMapHomologicalComplex_inv_comp_ι'_f_zero X I, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- In degree `0`, the cohomology map induced by `F.rightDerivedFunctorPlusUnit` on `X[0]`
followed by `F.rightDerivedFunctorPlusHomologyIso 0` identifies with `F.toRightDerivedZero`
under the canonical single-complex identifications. -/
@[reassoc]
lemma homologyFunctor_map_rightDerivedFunctorPlusUnit_comp_homologyIso_hom_app (X : C) :
    (DerivedCategory.Plus.homologyFunctor D (0 : ℤ)).map
        (F.rightDerivedFunctorPlusUnit.app
          ((TauCeti.CochainComplex.Plus.singleFunctor C 0).obj X)) ≫
      (DerivedCategory.Plus.homologyFunctor D (0 : ℤ)).map
        (F.rightDerivedFunctorPlus.map
          ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).inv.app X)) ≫
      (F.rightDerivedFunctorPlusHomologyIso 0).hom.app X =
    (TauCeti.DerivedCategory.Plus.homologyFunctorFactors D (0 : ℤ)).hom.app
        (F.mapCochainComplexPlus.obj
          ((TauCeti.CochainComplex.Plus.singleFunctor C 0).obj X)) ≫
      HomologicalComplex.homologyMap
        (F.mapCochainComplexPlusCompι.hom.app
          ((TauCeti.CochainComplex.Plus.singleFunctor C 0).obj X) ≫
          (F.mapHomologicalComplex (.up ℤ)).map
            ((TauCeti.CochainComplex.Plus.singleFunctorCompιIso C 0).hom.app X) ≫
          (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) (0 : ℤ) ≫
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (F.obj X)).hom ≫
      F.toRightDerivedZero.app X := by
  let I := injectiveResolution X
  -- Step 1: cancel `I.isoRightDerivedObj F 0` to express
  -- `rightDerivedFunctorPlusHomologyIso` via `I`.
  rw [← cancel_mono (I.isoRightDerivedObj F 0).hom, Category.assoc, Category.assoc,
    F.rightDerivedFunctorPlusHomologyIso_hom_app_comp_isoRightDerivedObj 0 X I,
    I.toRightDerivedZero_eq F]
  -- Step 2: collapse the `singleFunctorIsoCompQ` pair and apply the unit-resolution identity.
  have hunit :
      F.rightDerivedFunctorPlusUnit.app
          ((TauCeti.CochainComplex.Plus.singleFunctor C 0).obj X) ≫
        F.rightDerivedFunctorPlus.map
          ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).inv.app X) ≫
        F.rightDerivedFunctorPlus.map
          ((TauCeti.DerivedCategory.Plus.singleFunctorIsoCompQ C 0).hom.app X) ≫
        (F.rightDerivedFunctorPlusObjIsoOfResolution I.ιPlus).hom =
      DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map I.ιPlus) := by
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    rw [F.rightDerivedFunctorPlus.map_id, Category.id_comp,
      F.rightDerivedFunctorPlusUnit_app_comp_rightDerivedFunctorPlusObjIsoOfResolution_hom]
  have hlhs := reassoc_of% congrArg (DerivedCategory.Plus.homologyFunctor D (0 : ℤ)).map hunit
  simp only [Functor.map_comp, Category.assoc] at hlhs
  -- Step 3: transport `Q.map (F(I.ιPlus))` through `homologyFunctorFactors` naturality.
  have hfac :=
    (TauCeti.DerivedCategory.Plus.homologyFunctorFactors D (0 : ℤ)).hom.naturality
      (F.mapCochainComplexPlus.map I.ιPlus)
  dsimp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.ι_map,
    Functor.mapCochainComplexPlus_map_hom, HomologicalComplex.homologyFunctor_map] at hfac
  rw [F.rightDerivedFunctorPlusHomologyObjIsoOfResolution_hom]
  simp only [Category.assoc, Int.natCast_zero]
  rw [hlhs, reassoc_of% hfac]
  simp only [Iso.inv_hom_id, Category.comp_id]
  refine congrArg
    ((TauCeti.DerivedCategory.Plus.homologyFunctorFactors D (0 : ℤ)).hom.app
      (F.mapCochainComplexPlus.obj
        ((TauCeti.CochainComplex.Plus.singleFunctor C 0).obj X)) ≫ ·) ?_
  -- Step 4: expand `I.cochainComplexPlusHomologyIso` and cancel the `eqToHom` pair,
  -- reducing to `I.ι'`.
  rw [I.cochainComplexPlusHomologyIso_hom, I.ιPlus_hom]
  have hsingle := F.mapCochainComplexPlusCompι_hom_app
    ((TauCeti.CochainComplex.Plus.singleFunctor C 0).obj X)
  dsimp only [Functor.comp_obj, ObjectProperty.ι_obj, Functor.mapCochainComplexPlus_obj_obj]
    at hsingle ⊢
  rw [hsingle, Category.id_comp, TauCeti.CochainComplex.Plus.singleFunctorCompιIso_hom_app]
  simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp, Category.assoc,
    Int.natCast_zero]
  have heq :
      HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (.up ℤ)).map (eqToHom I.cochainComplexPlus_obj.symm))
          (0 : ℤ) ≫
        HomologicalComplex.homologyMap
          ((F.mapHomologicalComplex (.up ℤ)).map (eqToHom I.cochainComplexPlus_obj))
          (0 : ℤ) =
        𝟙 _ := by
    simp [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp]
  rw [reassoc_of% heq, F.homologyMap_ι'_comp_extendHomologyIso_hom X I]

end DegreeZero

end CategoryTheory.Functor
