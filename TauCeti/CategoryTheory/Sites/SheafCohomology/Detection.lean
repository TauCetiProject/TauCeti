/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.DenseSubsite.Basic
public import TauCeti.CategoryTheory.Sites.Homology
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Detecting zero complexes by derived sections

Let G be a cover-dense functor into a site. For sheaves with values in an abelian category
admitting sheafification, vanishing of derived sections on the image of G detects zero objects
of the unbounded derived category, provided K-injective resolutions exist
(`CategoryTheory.GrothendieckTopology.isZero_of_isZero_rightDerivedFunctor_sheafSections`).

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.17, proof, p. 121.
* `CategoryTheory.GrothendieckTopology.homologyFunctorIsoSheafify` and
  `CategoryTheory.Functor.rightDerivedFunctorObjIso`.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory TauCeti

universe w w'

namespace CategoryTheory.GrothendieckTopology

variable {C₀ : Type*} {C : Type*} [Category* C₀] [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category* A] [Abelian A] [HasSheafify J A]
  [HasDerivedCategory.{w} (Sheaf J A)] [HasDerivedCategory.{w'} A]
  [HasKInjectiveResolutions (Sheaf J A)]

/-- Vanishing of derived sections on the image of a cover-dense functor detects zero
in the unbounded derived category of sheaves. -/
theorem isZero_of_isZero_rightDerivedFunctor_sheafSections (G : C₀ ⥤ C) [G.IsCoverDense J]
    (K : DerivedCategory (Sheaf J A))
    (hK : ∀ Y, IsZero (((sheafSections J A).obj (op (G.obj Y))).rightDerivedFunctor.obj K)) :
    IsZero K := by
  let I := ((kInjectiveReplacement _).obj K).as
  let e : Q.obj I ≅ K := QObjKInjectiveReplacementIso K
  apply IsZero.of_iso _ e.symm
  apply isZero_of_isZero_homology
  intro n
  let c := ComplexShape.up ℤ
  let L := ((sheafToPresheaf J A).mapHomologicalComplex c).obj I
  let P := (HomologicalComplex.homologyFunctor _ c n).obj L
  let i := (homologyFunctorFactors (Sheaf J A) n).app I ≪≫
    (J.homologyFunctorIsoSheafify A c n).app I
  refine IsZero.of_iso
    (Functor.IsCoverDense.isZero_presheafToSheaf_of_isZero_obj G (K := J) P ?_) i
  intro Y
  let F := (sheafSections J A).obj (op (G.obj Y))
  let E := (evaluation Cᵒᵖ A).obj (op (G.obj Y))
  let j := (F.rightDerivedFunctor.mapIso e).symm ≪≫ F.rightDerivedFunctorObjIso I
  let u := (Functor.mapHomologicalComplexCompIso
    (sheafSectionsNatIsoEvaluation J A (X := G.obj Y)).symm c).app I
  let k := (homologyFunctor A n).mapIso j ≪≫
    (homologyFunctorFactors A n).app ((F.mapHomologicalComplex c).obj I) ≪≫
    (HomologicalComplex.homologyFunctor A c n).mapIso u.symm ≪≫
    (E.mapHomologicalComplexCompHomologyFunctorIso c n).app L
  exact ((homologyFunctor A n).map_isZero (hK Y)).of_iso k.symm

end CategoryTheory.GrothendieckTopology
