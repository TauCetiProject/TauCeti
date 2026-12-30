/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cohomology in the derived category of the class of a complex

Let `C` be an abelian category. Mathlib identifies the cohomology of the object `Q(K)` of the
derived category represented by a cochain complex `K` with the cohomology of `K`
(`DerivedCategory.homologyFunctorFactors`). This file gives the same identification for the object
`Qh(K)`, the image of the class of `K` in the homotopy category
(`DerivedCategory.homologyQhIso`), naturally in `K`
(`DerivedCategory.homologyQhIso_hom_naturality`). For the single complex with `X` in degree `n`,
the identification of its cohomology in degree `n` with `X` through `Qh` is Mathlib's
identification of the cohomology of a single complex
(`DerivedCategory.singleFunctorCompHomologyFunctorIso_inv_app_comp_homologyQhIso_hom_app`).
-/

public section

noncomputable section

open CategoryTheory

namespace DerivedCategory

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The cohomology of the class of a cochain complex in the derived category, formed through the
homotopy category, is the cohomology of the complex. -/
def homologyQhIso (n : ℤ) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ Qh) ⋙ homologyFunctor C n ≅
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n :=
  Functor.isoWhiskerRight (quotientCompQhIso C) (homologyFunctor C n) ≪≫ homologyFunctorFactors C n

variable {C}

/-- The identification `homologyQhIso` is the one of `homologyFunctorFactors`, under the isomorphism
of the two images of a complex in the derived category. -/
theorem homologyQhIso_hom_app (K : CochainComplex C ℤ) (n : ℤ) :
    (homologyQhIso C n).hom.app K =
      (homologyFunctor C n).map ((quotientCompQhIso C).hom.app K) ≫
        (homologyFunctorFactors C n).hom.app K :=
  (rfl)

/-- The inverse of `homologyQhIso` in terms of the inverse of `homologyFunctorFactors`. -/
theorem homologyQhIso_inv_app (K : CochainComplex C ℤ) (n : ℤ) :
    (homologyQhIso C n).inv.app K =
      (homologyFunctorFactors C n).inv.app K ≫
        (homologyFunctor C n).map ((quotientCompQhIso C).inv.app K) :=
  (rfl)

/-- The identification `homologyQhIso` is natural in the complex. -/
@[reassoc (attr := simp), elementwise]
theorem homologyQhIso_hom_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (homologyFunctor C n).map (Qh.map ((HomotopyCategory.quotient C _).map f)) ≫
        (homologyQhIso C n).hom.app L =
      (homologyQhIso C n).hom.app K ≫ HomologicalComplex.homologyMap f n :=
  (homologyQhIso C n).hom.naturality f

/-- For the single complex with `X` in degree `n`, Mathlib's identification of `X` with its
cohomology in degree `n` in the derived category, followed by the identification `homologyQhIso`
with the cohomology of the complex itself, is the identification of `X` with the cohomology of the
single complex. -/
theorem singleFunctorCompHomologyFunctorIso_inv_app_comp_homologyQhIso_hom_app (n : ℤ) (X : C) :
    (singleFunctorCompHomologyFunctorIso C n).inv.app X ≫
        (homologyFunctor C n).map ((singleFunctorIsoCompQ C n).hom.app X ≫
          (quotientCompQhIso C).inv.app ((CochainComplex.singleFunctor C n).obj X)) ≫
        (homologyQhIso C n).hom.app ((CochainComplex.singleFunctor C n).obj X) =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n X).inv := by
  simp only [Functor.id_obj, HomologicalComplex.homologyFunctor_obj, Functor.comp_obj,
    singleFunctorCompHomologyFunctorIso, SingleFunctors.evaluation_obj,
    SingleFunctors.postcomp_functor, HomologicalComplex.homologyFunctorSingleIso, Iso.trans_inv,
    Functor.isoWhiskerLeft_inv, Category.assoc, Functor.isoWhiskerRight_inv, Functor.mapIso_inv,
    SingleFunctors.evaluation_map, singleFunctorsPostcompQIso_inv_hom, NatTrans.comp_app,
    NatIso.ofComponents_inv_app, Q_obj_single_obj, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, NatTrans.id_app,
    CategoryTheory.Functor.map_id, Category.comp_id,
    HomotopyCategory.quotient_obj_singleFunctors_obj, singleFunctorIsoCompQ_hom_app,
    homologyQhIso_hom_app]
  -- The object `(singleFunctor C n).obj X` is `Q.obj ((CochainComplex.singleFunctor C n).obj X)`,
  -- and the complex `(CochainComplex.singleFunctor C n).obj X` is `(single C _ n).obj X`, but both
  -- only by unfolding, so the remaining cancellations are `erw` steps.
  erw [Category.id_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg (_ ≫ ·) (Iso.inv_hom_id_app (homologyFunctorFactors C n) _)
    |>.trans (Category.comp_id _)

end DerivedCategory
