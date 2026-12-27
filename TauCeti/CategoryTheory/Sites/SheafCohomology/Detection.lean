/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Homology
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Detecting zero complexes by derived sections

For a site with a covering family of basis objects over each object, the sheafification of
an abelian presheaf vanishing on the basis is zero
(`CategoryTheory.GrothendieckTopology.isZero_presheafToSheaf_of_basis`).
With K-injective resolutions, the same test using derived sections detects zero complexes
of abelian sheaves (`CategoryTheory.GrothendieckTopology.isZero_of_derivedSections_basis`).

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.17, proof, p. 121.
* `CategoryTheory.GrothendieckTopology.homologyFunctorIsoSheafify` and
  `CategoryTheory.Functor.rightDerivedFunctorObjIso`.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory TauCeti

universe v w w'

namespace CategoryTheory.GrothendieckTopology

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [J.HasSheafCompose (forget AddCommGrpCat.{v})]
  {B : C → Prop}

/-- If objects of the basis cover each object, an abelian presheaf vanishing on them
has zero sheafification. -/
theorem isZero_presheafToSheaf_of_basis
    (hB : ∀ X, Sieve.generate (fun {Y} (_ : Y ⟶ X) ↦ B Y) ∈ J X)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) (hP : ∀ X, B X → IsZero (P.obj (op X))) :
    IsZero ((presheafToSheaf J _).obj P) := by
  let S := (presheafToSheaf J _).obj P
  rw [IsZero.iff_id_eq_zero]
  apply (sheafToPresheaf J _).map_injective
  change 𝟙 S.obj = 0
  apply CategoryTheory.sheafify_hom_ext J _ _ S.property
  rw [Category.comp_id, comp_zero]
  ext X x
  let R : Presieve X.unop := fun {Y} _ ↦ B Y
  have hs : Presieve.IsSeparatedFor (S.obj ⋙ forget _) R :=
    Presieve.isSeparatedFor_iff_generate.mpr fun _ x y hx hy ↦
      S.property.isSeparated X.unop _ (hB X.unop) x y fun Y f hf ↦
        (hx f hf).trans (hy f hf).symm
  apply hs.ext
  intro Y f hf
  change (S.obj.map f.op) ((CategoryTheory.toSheafify J P).app X x) = (S.obj.map f.op) 0
  rw [map_zero, ← NatTrans.naturality_apply]
  have hz : P.map f.op x = 0 :=
    congrArg (fun g : P.obj (op Y) ⟶ P.obj (op Y) ↦ g (P.map f.op x))
      ((IsZero.iff_id_eq_zero _).mp (hP Y hf))
  rw [hz, map_zero]

variable [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasDerivedCategory.{w'} AddCommGrpCat.{v}] [HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]

/-- Vanishing of derived sections on a covering basis detects zero in the unbounded
derived category of abelian sheaves. -/
theorem isZero_of_derivedSections_basis
    (hB : ∀ X, Sieve.generate (fun {Y} (_ : Y ⟶ X) ↦ B Y) ∈ J X)
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{v}))
    (hK : ∀ X, B X → IsZero (((sheafSections J _).obj (op X)).rightDerivedFunctor.obj K)) :
    IsZero K := by
  let I := ((kInjectiveReplacement _).obj K).as
  let e : Q.obj I ≅ K := ((quotientCompQhIso _).app I).symm ≪≫
    (asIso (kInjectiveReplacementAdjunction _).counit).app K
  apply IsZero.of_iso _ e.symm
  apply isZero_of_isZero_homology
  intro n
  let c := ComplexShape.up ℤ
  let A := AddCommGrpCat.{v}
  let L := ((sheafToPresheaf J A).mapHomologicalComplex c).obj I
  let P := (HomologicalComplex.homologyFunctor _ c n).obj L
  let i := (homologyFunctorFactors (Sheaf J A) n).app I ≪≫
    (J.homologyFunctorIsoSheafify A c n).app I
  refine IsZero.of_iso (isZero_presheafToSheaf_of_basis hB P ?_) i
  intro X hx
  let F := (sheafSections J A).obj (op X)
  let E := (evaluation Cᵒᵖ A).obj (op X)
  let j := (F.rightDerivedFunctor.mapIso e).symm ≪≫ F.rightDerivedFunctorObjIso I
  let k := (homologyFunctor A n).mapIso j ≪≫ (homologyFunctorFactors A n).app _ ≪≫
    (E.mapHomologicalComplexCompHomologyFunctorIso c n).app L
  exact ((homologyFunctor A n).map_isZero (hK X hx)).of_iso k.symm

end CategoryTheory.GrothendieckTopology

