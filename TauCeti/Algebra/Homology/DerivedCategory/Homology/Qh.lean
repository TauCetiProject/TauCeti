/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

import TauCeti.Algebra.Homology.DerivedCategory.SingleHomology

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
  rw [← cancel_epi ((singleFunctorCompHomologyFunctorIso C n).hom.app X),
    Iso.hom_inv_id_app_assoc, singleFunctorCompHomologyFunctorIso_hom_app, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, singleFunctorIsoCompQ_hom_app, Category.id_comp,
    homologyQhIso_hom_app, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  -- `CochainComplex.singleFunctor C n` is `HomologicalComplex.single C _ n` by definition.
  exact (congrArg (· ≫ _) ((homologyFunctor C n).map_id _)).trans (Category.id_comp _)

end DerivedCategory
