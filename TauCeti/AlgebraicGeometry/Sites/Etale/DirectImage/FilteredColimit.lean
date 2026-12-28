/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Sites.Etale.FilteredColimit
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage

/-!
# Filtered colimits and higher direct images on the small étale site

For a quasi-compact quasi-separated scheme morphism, the higher direct image
functors on abelian étale sheaves commute with filtered colimits. A base change
to an affine étale test scheme is quasi-compact and quasi-separated, so the
cohomology presheaf on the affine étale site commutes with these colimits.
Sheafification then gives the result on the small étale site.

This is the fixed-morphism case of Stacks Project, Lemma 59.51.7 (Tag 09Z1).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

universe w w' u

/-- Higher direct image along a quasi-compact quasi-separated morphism commutes
with essentially small filtered colimits of abelian étale sheaves. -/
theorem preservesColimitsOfShape_smallEtaleHigherDirectImage {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (n : ℕ) (I : Type w) [Category.{w'} I]
    [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I (f.smallEtaleBaseChange.sheafHigherDirectImage
      AddCommGrpCat.{u} (smallEtaleTopology Y) (smallEtaleTopology X) n) := by
  let A := AddCommGrpCat.{u}
  let J := smallEtaleTopology Y
  let K := smallEtaleTopology X
  let Jₐ := AffineEtale.topology Y
  let G := AffineEtale.Spec Y
  let R := (AffineEtale.sheafEquiv Y A).inverse
  let H := Sheaf.cohomologyPresheafFunctor K n ⋙
    (Functor.whiskeringLeft _ _ A).obj f.smallEtaleBaseChange.op
  let P := (Functor.whiskeringLeft _ _ A).obj G.op
  have hH : PreservesColimitsOfShape I (H ⋙ P) := by
    apply preservesColimitsOfShape_of_evaluation _ I
    intro V
    let U := G.obj V.unop
    have : IsAffine U.left := inferInstanceAs (IsAffine (Spec V.unop.left.unop))
    let p : (f.smallEtaleBaseChange.obj U).left ⟶ U.left := pullback.fst U.hom f
    have hp := (f.isPullback_smallEtaleBaseChange_obj U).flip
    have : QuasiCompact p :=
      quasiCompact_isStableUnderBaseChange.of_isPullback hp ‹QuasiCompact f›
    have : QuasiSeparated p :=
      quasiSeparated_isStableUnderBaseChange.of_isPullback hp ‹QuasiSeparated f›
    have : CompactSpace (f.smallEtaleBaseChange.obj U).left :=
      QuasiCompact.compactSpace_of_compactSpace p
    have : QuasiSeparatedSpace (f.smallEtaleBaseChange.obj U).left :=
      quasiSeparatedSpace_of_quasiSeparated p
    exact Etale.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation
      (f.smallEtaleBaseChange.obj U) n I
  have hcomp : PreservesColimitsOfShape I ((H ⋙ P) ⋙ presheafToSheaf Jₐ A) :=
    comp_preservesColimitsOfShape _ _
  let e : (H ⋙ P) ⋙ presheafToSheaf Jₐ A ≅
      f.smallEtaleBaseChange.sheafHigherDirectImage A J K n ⋙ R :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft H
        (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility Jₐ J G A) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (f.smallEtaleBaseChange.sheafHigherDirectImageIsoSheafify J K n).symm R
  let F := f.smallEtaleBaseChange.sheafHigherDirectImage A J K n
  have : PreservesColimitsOfShape I (F ⋙ R) := preservesColimitsOfShape_of_natIso e
  exact preservesColimitsOfShape_of_reflects_of_preserves F R

end AlgebraicGeometry.Scheme.Hom
