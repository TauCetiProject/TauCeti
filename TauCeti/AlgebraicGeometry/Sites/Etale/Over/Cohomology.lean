/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Sheafify
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Over

/-!
# Cohomology on a localized small étale site

For an étale scheme `V` over `X`, cohomology at `V` agrees with cohomology of the
restricted sheaf at the terminal object of the small étale site of `V.left`.
The formula on classes composes restriction to the slice, transport along the
equivalence of sites and the comparison of the two restricted sheaves.
-/

public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Etale

universe u

variable {X : Scheme.{u}} (V : X.Etale)
  (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ)

local notation "T" => Etale.mk (𝟙 V.left)
local notation "W" => V.iteratedSliceEquiv.inverse.obj T

/-- Cohomology at an étale object is cohomology of the restriction to its small étale site. -/
def cohomologyPresheafObjIsoSmallEtaleMap :
    (F.cohomologyPresheaf n).obj (op V) ≅
      ((V.hom.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u}
        (smallEtaleTopology V.left) (smallEtaleTopology X)).obj F).H' n T :=
  (F.cohomologyPresheaf n).mapIso
    (V.iteratedSliceEquivInverseCompForgetIso.app T ≪≫ V.hom.smallEtaleMapObjIdIso).op ≪≫
    (((smallEtaleTopology X).cohomologyPresheafFunctorOverIso V n).app F).app (op W) ≪≫
    (TauCeti.CategoryTheory.cohomologyPresheafObjIsoSheafCongr
      ((smallEtaleTopology X).over V) (smallEtaleTopology V.left) V.iteratedSliceEquiv
      (F.over V) n T).symm ≪≫
    ((Sheaf.cohomologyPresheafFunctor (smallEtaleTopology V.left) n).mapIso
      (V.overSheafEquivObjOverIso _ F)).app (op T)

/-- Localization sends a class through the over-site and site-equivalence comparisons,
then identifies the transported coefficients with the restriction along the étale map. -/
lemma cohomologyPresheafObjIsoSmallEtaleMap_hom_apply (x : F.H' n V) :
    (V.cohomologyPresheafObjIsoSmallEtaleMap F n).hom x =
      (((Sheaf.cohomologyPresheafFunctor (smallEtaleTopology V.left) n).mapIso
        (V.overSheafEquivObjOverIso _ F)).app (op T)).hom
        ((TauCeti.CategoryTheory.cohomologyPresheafObjIsoSheafCongr
          ((smallEtaleTopology X).over V) (smallEtaleTopology V.left) V.iteratedSliceEquiv
          (F.over V) n T).inv
          (((((smallEtaleTopology X).cohomologyPresheafFunctorOverIso V n).app F).app (op W)).hom
            (((F.cohomologyPresheaf n).mapIso
              (V.iteratedSliceEquivInverseCompForgetIso.app T ≪≫
                V.hom.smallEtaleMapObjIdIso).op).hom x))) := by
  simp only [cohomologyPresheafObjIsoSmallEtaleMap, Iso.trans_hom, ConcreteCategory.comp_apply,
    Iso.symm_hom]
  -- Evaluation of the cohomology presheaf at op V has carrier F.H' n V.
  rfl

end AlgebraicGeometry.Scheme.Etale
