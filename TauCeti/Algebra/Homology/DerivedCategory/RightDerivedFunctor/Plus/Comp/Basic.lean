/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.Plus.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import TauCeti.CategoryTheory.Functor.Derived.RightDerived.Composition

import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift

/-!
# Composition of bounded below right derived functors

Let `F : C ⥤ D` and `G : D ⥤ E` be additive functors between abelian categories, where `C` and `D`
have enough injectives. Write `RF = F.rightDerivedFunctorPlus` for Mathlib's right derived functor
on the bounded below derived category. There is a canonical natural transformation
`R(F ⋙ G) ⟶ RF ⋙ RG` (`CategoryTheory.Functor.rightDerivedFunctorPlusCompTrans`), which commutes
with the shift. It is the only one whose composite with the unit `G(F(K)) ⟶ R(F ⋙ G)(K)`, for each
bounded below complex `K`, is `G(F(K)) ⟶ RG(F(K)) ⟶ RG(RF(K))`, the unit of `RG` at `F(K)` followed
by `RG` of the unit of `RF` at `K`
(`CategoryTheory.Functor.comp_rightDerivedFunctorPlusCompTrans_app`,
`CategoryTheory.Functor.eq_rightDerivedFunctorPlusCompTrans`).

At a bounded below complex `K` where the units of `R(F ⋙ G)` and `RF` are isomorphisms, for instance
one with injective terms, this transformation is an isomorphism exactly when the unit
`G(F(K)) ⟶ RG(F(K))` is (`CategoryTheory.Functor.isIso_rightDerivedFunctorPlusCompTrans_app_iff`).

**Grothendieck's criterion** (`CategoryTheory.Functor.isIso_rightDerivedFunctorPlusCompTrans_iff`)
says that, for a left exact `G`, the transformation is an isomorphism if and only if `F` sends
injective objects to right acyclic objects for `G`. For such `F` and `G`, it gives the isomorphism
`R(F ⋙ G) ≅ RF ⋙ RG` (`CategoryTheory.Functor.rightDerivedFunctorPlusCompIso`), and `simp` cancels
the canonical transformation and its components against the inverse of this isomorphism. For every
additive `G`, if the transformation is an isomorphism at an injective object `I` placed in degree
`0`, then `F(I)` is right acyclic for `G`. This holds more generally for an object `X` such that the
units of `R(F ⋙ G)` and `RF` are isomorphisms at `X` placed in degree `0`
(`CategoryTheory.Functor.isRightAcyclic_obj_of_isIso_rightDerivedFunctorPlusCompTrans_app_single`).

If `F` sends injectives to right acyclic objects for the left exact functor `G`, the classical
derived functors of `F ⋙ G` at `X` are the cohomology of `RG(RF(X[0]))`
(`CategoryTheory.Functor.rightDerivedCompPlusHomologyIso`).

For unbounded complexes and `F` preserving K-injective complexes, see
`CategoryTheory.Functor.rightDerivedFunctorCompIso`.

The comparison on cohomology and its component formula are adapted from Richard Eager’s
unpublished Lean formalization of Grassmannians. They follow the unbounded comparison
`CategoryTheory.Functor.rightDerivedCompHomologyIso` by the Tau Ceti contributors.

## References

* [Stacks Project, Section 13.22 (Tag 015L)](https://stacks.math.columbia.edu/tag/015L), especially
  [Lemma 13.22.1 (Tag 015M)](https://stacks.math.columbia.edu/tag/015M), where `F` is also assumed
  to be left exact.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Limits

universe w w' w'' v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {E : Type u''} [Category.{v''} E] [Abelian E] (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [EnoughInjectives C] [HasDerivedCategory.{w} C] [EnoughInjectives D]
  [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]

/-- The canonical natural transformation `R(F ⋙ G) ⟶ RF ⋙ RG` between bounded below right derived
functors, for additive functors `F` and `G`. It is Mathlib's comparison morphism
`CategoryTheory.Functor.natTransOfIsRightDerivedFunctorComp` for the units on bounded below
complexes. -/
def rightDerivedFunctorPlusCompTrans :
    (F ⋙ G).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  natTransOfIsRightDerivedFunctorComp (mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G)))
    Plus.Q Plus.Q Plus.Q (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit

/-- The canonical transformation `R(F ⋙ G) ⟶ RF ⋙ RG` is Mathlib's comparison morphism for the units
on bounded below complexes. -/
lemma rightDerivedFunctorPlusCompTrans_def :
    F.rightDerivedFunctorPlusCompTrans G =
      natTransOfIsRightDerivedFunctorComp (mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G)))
        Plus.Q Plus.Q Plus.Q (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
        G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit :=
  (rfl)

/-- The canonical transformation `R(F ⋙ G) ⟶ RF ⋙ RG` commutes with the shift. -/
instance : NatTrans.CommShift (F.rightDerivedFunctorPlusCompTrans G) ℤ := by
  rw [rightDerivedFunctorPlusCompTrans_def]
  infer_instance

/-- The unit of `R(F ⋙ G)` followed by the canonical transformation `R(F ⋙ G) ⟶ RF ⋙ RG` is the unit
of `RG` followed by `RG` applied to the unit of `RF`. For the components at a complex, see
`CategoryTheory.Functor.comp_rightDerivedFunctorPlusCompTrans_app`. -/
@[reassoc (attr := simp)]
lemma comp_whiskerLeft_rightDerivedFunctorPlusCompTrans :
    (F ⋙ G).rightDerivedFunctorPlusUnit ≫
        whiskerLeft Plus.Q (F.rightDerivedFunctorPlusCompTrans G) =
      whiskerRight (mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G))).inv Plus.Q ≫
        (associator _ _ _).hom ≫
          whiskerLeft F.mapCochainComplexPlus G.rightDerivedFunctorPlusUnit ≫
            (associator _ _ _).inv ≫
              whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
                (associator _ _ _).hom := by
  rw [rightDerivedFunctorPlusCompTrans_def, comp_whiskerLeft_natTransOfIsRightDerivedFunctorComp]

/-- On a bounded below complex `K`, the unit `G(F(K)) ⟶ R(F ⋙ G)(K)` followed by the canonical
transformation `R(F ⋙ G) ⟶ RF ⋙ RG` is the unit `G(F(K)) ⟶ RG(F(K))` followed by `RG` applied to
the unit `F(K) ⟶ RF(K)`. -/
@[reassoc (attr := simp)]
lemma comp_rightDerivedFunctorPlusCompTrans_app (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (F.rightDerivedFunctorPlusCompTrans G).app (Plus.Q.obj K) =
      Plus.Q.map ((mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
          G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  rw [rightDerivedFunctorPlusCompTrans_def, comp_natTransOfIsRightDerivedFunctorComp_app]

/-- A natural transformation `R(F ⋙ G) ⟶ RF ⋙ RG` with the property of
`CategoryTheory.Functor.comp_rightDerivedFunctorPlusCompTrans_app` is the canonical one. -/
lemma eq_rightDerivedFunctorPlusCompTrans
    (t : (F ⋙ G).rightDerivedFunctorPlus ⟶
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
    (ht : ∀ K : CochainComplex.Plus C,
      (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫ t.app (Plus.Q.obj K) =
        Plus.Q.map ((mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
          G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
            G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)) :
    t = F.rightDerivedFunctorPlusCompTrans G := by
  rw [rightDerivedFunctorPlusCompTrans_def]
  exact eq_natTransOfIsRightDerivedFunctorComp _ _ _ _ _ _ _ _ t ht

/-- Let `K` be a bounded below complex at which the units `G(F(K)) ⟶ R(F ⋙ G)(K)` and
`F(K) ⟶ RF(K)` are isomorphisms, for instance one with injective terms. Then the canonical
transformation `R(F ⋙ G) ⟶ RF ⋙ RG` is an isomorphism at `K` if and only if the unit
`G(F(K)) ⟶ RG(F(K))` is an isomorphism. -/
lemma isIso_rightDerivedFunctorPlusCompTrans_app_iff (K : CochainComplex.Plus C)
    [IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app K)]
    [IsIso (F.rightDerivedFunctorPlusUnit.app K)] :
    IsIso ((F.rightDerivedFunctorPlusCompTrans G).app (Plus.Q.obj K)) ↔
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)) := by
  rw [rightDerivedFunctorPlusCompTrans_def, isIso_natTransOfIsRightDerivedFunctorComp_app_iff]

/-- Let `X` be an object at which the units `G(F(X[0])) ⟶ R(F ⋙ G)(X[0])` and `F(X[0]) ⟶ RF(X[0])`
are isomorphisms, for instance an injective object. If the canonical transformation
`R(F ⋙ G) ⟶ RF ⋙ RG` is an isomorphism at `X[0]`, then `F(X)` is right acyclic for `G`. Here `X[0]`
is the single complex `(CochainComplex.singleFunctor C 0).obj X`, regarded as a bounded below
complex, and `G` need not be left exact. -/
theorem isRightAcyclic_obj_of_isIso_rightDerivedFunctorPlusCompTrans_app_single (X : C)
    [IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩)]
    [IsIso (F.rightDerivedFunctorPlusUnit.app
      ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩)]
    [IsIso ((F.rightDerivedFunctorPlusCompTrans G).app
      (Plus.Q.obj ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩))] :
    G.IsRightAcyclic (F.obj X) := by
  have hX := (F.isIso_rightDerivedFunctorPlusCompTrans_app_iff G
    ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩).1 inferInstance
  -- `F` applied to the complex `X[0]` is `F(X)[0]`
  let e : F.mapCochainComplexPlus.obj ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩ ≅
      ⟨(CochainComplex.singleFunctor D 0).obj (F.obj X), 0, inferInstance⟩ :=
    ObjectProperty.isoMk _ ((F.mapCochainComplexSingleFunctor 0).app X)
  have := (NatTrans.isIso_app_iff_of_iso G.rightDerivedFunctorPlusUnit e).1 hX
  exact G.isRightAcyclic_of_isIso_rightDerivedFunctorPlusUnit_app_single (F.obj X)

/-- **Grothendieck's criterion.** For an additive functor `F` and a left exact functor `G`, the
canonical transformation `R(F ⋙ G) ⟶ RF ⋙ RG` is an isomorphism if and only if `F` sends injective
objects to right acyclic objects for `G`. -/
theorem isIso_rightDerivedFunctorPlusCompTrans_iff [PreservesFiniteLimits G] :
    IsIso (F.rightDerivedFunctorPlusCompTrans G) ↔
      ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I) := by
  refine ⟨fun _ I _ ↦
    F.isRightAcyclic_obj_of_isIso_rightDerivedFunctorPlusCompTrans_app_single G I,
    fun hFG ↦ ?_⟩
  -- it is enough to consider bounded below complexes of injective objects
  rw [(CochainComplex.Plus.localizerMorphism C).isIso_iff_of_hasRightResolutions Plus.Q]
  intro K
  rw [CochainComplex.Plus.localizerMorphism_functor]
  -- the terms of `F(K)` are the images under `F` of the injective terms of `K`
  exact (F.isIso_rightDerivedFunctorPlusCompTrans_app_iff G _).2
    (G.isIso_rightDerivedFunctorPlusUnit_app_of_isRightAcyclic _
      fun n ↦ hFG _ (K.obj.X n).property)

/-- **The right derived functor of a composite.** If `F` sends injective objects to right acyclic
objects for the left exact functor `G`, then `R(F ⋙ G) ≅ RF ⋙ RG`, through the canonical
transformation `CategoryTheory.Functor.rightDerivedFunctorPlusCompTrans`. -/
def rightDerivedFunctorPlusCompIso [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  have := (F.isIso_rightDerivedFunctorPlusCompTrans_iff G).2 hFG
  asIso (F.rightDerivedFunctorPlusCompTrans G)

/-- The isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` is the canonical transformation. -/
@[simp]
lemma rightDerivedFunctorPlusCompIso_hom [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    (F.rightDerivedFunctorPlusCompIso G hFG).hom = F.rightDerivedFunctorPlusCompTrans G := by
  simp only [rightDerivedFunctorPlusCompIso, asIso_hom]

/-- The canonical transformation `R(F ⋙ G) ⟶ RF ⋙ RG` followed by the inverse of the isomorphism
`CategoryTheory.Functor.rightDerivedFunctorPlusCompIso` is the identity. -/
@[map (attr := reassoc (attr := simp))]
lemma rightDerivedFunctorPlusCompTrans_comp_rightDerivedFunctorPlusCompIso_inv
    [PreservesFiniteLimits G] (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    F.rightDerivedFunctorPlusCompTrans G ≫ (F.rightDerivedFunctorPlusCompIso G hFG).inv = 𝟙 _ := by
  rw [← rightDerivedFunctorPlusCompIso_hom F G hFG, Iso.hom_inv_id]

/-- The inverse of the isomorphism `CategoryTheory.Functor.rightDerivedFunctorPlusCompIso` followed
by the canonical transformation `R(F ⋙ G) ⟶ RF ⋙ RG` is the identity. -/
@[map (attr := reassoc (attr := simp))]
lemma rightDerivedFunctorPlusCompIso_inv_comp_rightDerivedFunctorPlusCompTrans
    [PreservesFiniteLimits G] (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    (F.rightDerivedFunctorPlusCompIso G hFG).inv ≫ F.rightDerivedFunctorPlusCompTrans G = 𝟙 _ := by
  rw [← rightDerivedFunctorPlusCompIso_hom F G hFG, Iso.inv_hom_id]

/-- At an object `X`, the canonical transformation `R(F ⋙ G) ⟶ RF ⋙ RG` followed by the inverse of
the isomorphism `CategoryTheory.Functor.rightDerivedFunctorPlusCompIso` is the identity. -/
@[map (attr := reassoc (attr := simp))]
lemma rightDerivedFunctorPlusCompTrans_comp_rightDerivedFunctorPlusCompIso_inv_app
    [PreservesFiniteLimits G] (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I))
    (X : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusCompTrans G).app X ≫
      (F.rightDerivedFunctorPlusCompIso G hFG).inv.app X = 𝟙 _ := by
  rw [← rightDerivedFunctorPlusCompIso_hom F G hFG, Iso.hom_inv_id_app]

/-- At an object `X`, the inverse of the isomorphism
`CategoryTheory.Functor.rightDerivedFunctorPlusCompIso` followed by the canonical transformation
`R(F ⋙ G) ⟶ RF ⋙ RG` is the identity. -/
@[map (attr := reassoc (attr := simp))]
lemma rightDerivedFunctorPlusCompIso_inv_comp_rightDerivedFunctorPlusCompTrans_app
    [PreservesFiniteLimits G] (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I))
    (X : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusCompIso G hFG).inv.app X ≫
      (F.rightDerivedFunctorPlusCompTrans G).app X = 𝟙 _ := by
  rw [← rightDerivedFunctorPlusCompIso_hom F G hFG, Iso.inv_hom_id_app]

/-- The isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` commutes with the shift. -/
instance [PreservesFiniteLimits G] (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    NatTrans.CommShift (F.rightDerivedFunctorPlusCompIso G hFG).hom ℤ := by
  rw [rightDerivedFunctorPlusCompIso_hom]
  infer_instance

/-- If `F` sends injectives to right acyclic objects for the left exact functor `G`, then the
classical right derived functors of `F ⋙ G` are the cohomology of `RG(RF(X[0]))`:
`Rⁿ(F ⋙ G)(X) ≅ Hⁿ(RG(RF(X[0])))`, naturally in `X`. -/
def rightDerivedCompPlusHomologyIso [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) (n : ℕ) :
    (F ⋙ G).rightDerived n ≅
      Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⋙
        Plus.homologyFunctor E n :=
  ((F ⋙ G).rightDerivedFunctorPlusHomologyIso n).symm ≪≫
    isoWhiskerLeft (Plus.singleFunctor C 0)
      (isoWhiskerRight (F.rightDerivedFunctorPlusCompIso G hFG) (Plus.homologyFunctor E n) ≪≫
        associator _ _ _)

/-- On an object `X`, the isomorphism `Rⁿ(F ⋙ G)(X) ≅ Hⁿ(RG(RF(X[0])))` is the inverse of the
identification of `Hⁿ(R(F ⋙ G)(X[0]))` with `Rⁿ(F ⋙ G)(X)` followed by the cohomology of the
composite isomorphism `R(F ⋙ G) ≅ RF ⋙ RG` at `X[0]`. -/
lemma rightDerivedCompPlusHomologyIso_hom_app [PreservesFiniteLimits G]
    (hFG : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) (n : ℕ) (X : C) :
    (F.rightDerivedCompPlusHomologyIso G hFG n).hom.app X =
      ((F ⋙ G).rightDerivedFunctorPlusHomologyIso n).inv.app X ≫
        (Plus.homologyFunctor E n).map
          ((F.rightDerivedFunctorPlusCompTrans G).app ((Plus.singleFunctor C 0).obj X)) := by
  simp [rightDerivedCompPlusHomologyIso]

end CategoryTheory.Functor
