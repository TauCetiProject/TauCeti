/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift

/-!
# Comparison of bounded below and unbounded right derived functors

Let an abelian category have enough injectives and K-injective resolutions, and let
`F` be an additive functor from it into another abelian category. Its two right derived
functors agree on bounded below complexes: the inclusion of the bounded below derived
category intertwines `F.rightDerivedFunctorPlus` and `F.rightDerivedFunctor`.
The comparison is compatible with the maps from the image under `F` of a complex to its
derived image, and with shifts. In particular, cohomology of the bounded below derived
global sections agrees with cohomology of the total derived global sections.

The comparison supports the integration of the bounded below hypercohomology model in
HodgeConjecture PR 184 with the derived-category hypercohomology already defined in Tau Ceti.
See the bounded below construction at
<https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Cohomology/Hypercohomology.lean>.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]

/-- The unit of the bounded below right derived functor followed by inclusion into
the unbounded derived category. -/
def rightDerivedFunctorPlusCompιUnit :
    F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.ι ⟶
      DerivedCategory.Plus.Qh ⋙ (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι) :=
  (associator _ _ _).inv ≫ whiskerRight F.rightDerivedFunctorPlusUnith _ ≫
    (associator _ _ _).hom

/-- The included bounded below unit is the image of the bounded below unit under inclusion. -/
@[simp]
lemma rightDerivedFunctorPlusCompιUnit_app (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusCompιUnit.app K =
      DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlusUnith.app K) := by
  simp [rightDerivedFunctorPlusCompιUnit]

instance : NatTrans.CommShift F.rightDerivedFunctorPlusCompιUnit ℤ := by
  dsimp [rightDerivedFunctorPlusCompιUnit]
  infer_instance

instance : (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).IsRightDerivedFunctor
    F.rightDerivedFunctorPlusCompιUnit (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      rw [rightDerivedFunctorPlusCompιUnit_app]
      infer_instance)

variable [HasKInjectiveResolutions C]

/-- The unit of the unbounded right derived functor restricted to the bounded below
homotopy category. -/
def ιCompRightDerivedFunctorUnit :
    F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.ι ⟶
      DerivedCategory.Plus.Qh ⋙ (DerivedCategory.Plus.ι ⋙ F.rightDerivedFunctor) :=
  whiskerLeft _ (DerivedCategory.Plus.QhCompιIsoιCompQh D).hom ≫
    (associator _ _ _).inv ≫ whiskerRight F.mapHomotopyCategoryPlusCompι.hom _ ≫
    (associator _ _ _).hom ≫ whiskerLeft _ F.rightDerivedFunctorUnith ≫
    (associator _ _ _).inv ≫
    whiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh C).inv _ ≫
    (associator _ _ _).hom

omit [EnoughInjectives C] in
/-- The restricted unbounded unit identifies the two inclusions with their unbounded
counterparts and applies the unbounded unit. -/
@[simp]
lemma ιCompRightDerivedFunctorUnit_app (K : HomotopyCategory.Plus C) :
    F.ιCompRightDerivedFunctorUnit.app K =
      (DerivedCategory.Plus.QhCompιIsoιCompQh D).hom.app (F.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Qh.map (F.mapHomotopyCategoryPlusCompι.hom.app K) ≫
        F.rightDerivedFunctorUnith.app ((HomotopyCategory.Plus.ι C).obj K) ≫
          F.rightDerivedFunctor.map ((DerivedCategory.Plus.QhCompιIsoιCompQh C).inv.app K) := by
  simp [ιCompRightDerivedFunctorUnit]

instance : NatTrans.CommShift F.ιCompRightDerivedFunctorUnit ℤ := by
  dsimp [ιCompRightDerivedFunctorUnit]
  infer_instance

instance : (DerivedCategory.Plus.ι ⋙ F.rightDerivedFunctor).IsRightDerivedFunctor
    F.ιCompRightDerivedFunctorUnit (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      dsimp [ιCompRightDerivedFunctorUnit]
      let Y := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K
      obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff Y.obj.as).1 Y.property
      have : CochainComplex.IsStrictlyGE Y.obj.as n := hn
      have : ∀ i : ℤ, Injective (Y.obj.as.X i) := fun i ↦ inferInstanceAs
        (Injective (((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K).obj.as.X i))
      have : CochainComplex.IsKInjective Y.obj.as := CochainComplex.isKInjective_of_injective _ n
      have : IsIso (F.rightDerivedFunctorUnith.app Y.obj) := inferInstance
      infer_instance)

/-- The bounded below right derived functor agrees with the restriction of the unbounded
right derived functor after inclusion into the unbounded derived category. -/
def rightDerivedFunctorPlusCompιIso :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ F.rightDerivedFunctor :=
  Functor.rightDerivedNatIso _ _ F.rightDerivedFunctorPlusCompιUnit F.ιCompRightDerivedFunctorUnit
    (HomotopyCategory.Plus.quasiIso C) (Iso.refl _)

/-- The bounded-unbounded comparison intertwines the bounded below and the unbounded units. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctorPlusCompιIso_hom_fac :
    F.rightDerivedFunctorPlusCompιUnit ≫
        whiskerLeft DerivedCategory.Plus.Qh F.rightDerivedFunctorPlusCompιIso.hom =
      F.ιCompRightDerivedFunctorUnit := by
  simp [rightDerivedFunctorPlusCompιIso]

/-- Unit compatibility of the bounded-unbounded comparison on a bounded below complex. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctorPlusCompιIso_hom_fac_app (K : HomotopyCategory.Plus C) :
    (F.rightDerivedFunctorPlusUnith.app K).hom ≫
        F.rightDerivedFunctorPlusCompιIso.hom.app (DerivedCategory.Plus.Qh.obj K) =
      F.ιCompRightDerivedFunctorUnit.app K := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, rightDerivedFunctorPlusCompιUnit_app,
    ObjectProperty.ι_map] using congr($(F.rightDerivedFunctorPlusCompιIso_hom_fac).app K)

/-- The comparison between the bounded below and unbounded right derived functors respects
the shifts. -/
instance : NatTrans.CommShift F.rightDerivedFunctorPlusCompιIso.hom ℤ :=
  NatTrans.CommShift.of_isRightDerivedFunctor F.rightDerivedFunctorPlusCompιUnit
    F.ιCompRightDerivedFunctorUnit (𝟙 _) (HomotopyCategory.Plus.quasiIso C) (by simp)

end CategoryTheory.Functor
