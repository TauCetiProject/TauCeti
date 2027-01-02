/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.Stalk
public import TauCeti.AlgebraicGeometry.Sites.Etale.FilteredColimit
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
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
    let g : U.left ⟶ Y := U.hom
    have : CompactSpace (f.smallEtaleBaseChange.obj U).left :=
      inferInstanceAs (CompactSpace ↥(pullback g f))
    have : QuasiSeparatedSpace (f.smallEtaleBaseChange.obj U).left :=
      quasiSeparatedSpace_of_quasiSeparated (X := pullback g f) (pullback.fst g f)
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

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y) {p : Z ⟶ Spec (.of Ω)} {q : Z ⟶ X} (w : p ≫ y = q ≫ f)
  [QuasiCompact f] [QuasiSeparated f] [CompactSpace Z] [QuasiSeparatedSpace Z]

/-- The geometric fibre comparison in degree `n` is invertible on a filtered
colimit if it is invertible at every stage. This also applies to a commutative
square over the point with any quasi-compact quasi-separated test scheme. -/
theorem isIso_geometricFiberCohomologyMap_of_isColimit (n : ℕ)
    {I : Type w} [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I]
    {D : I ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {c : Cocone D}
    (hc : IsColimit c) (h : ∀ i, IsIso (f.geometricFiberCohomologyMap y w (D.obj i) n)) :
    IsIso (f.geometricFiberCohomologyMap y w c.pt n) := by
  let α : f.smallEtaleBaseChange.sheafHigherDirectImage AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology n ⋙ (pointSmallEtale y).sheafFiber ⟶
      q.smallEtalePullback AddCommGrpCat.{u} ⋙ Sheaf.functorH Z.smallEtaleTopology n :=
    { app := fun F ↦ f.geometricFiberCohomologyMap y w F n
      naturality := fun _ _ φ ↦ f.geometricFiberCohomologyMap_naturality y w φ n }
  have := f.preservesColimitsOfShape_smallEtaleHigherDirectImage n I
  have := Z.preservesColimitsOfShape_smallEtale_functorH n I
  exact TauCeti.isIso_app_coconePt_of_forall_isIso_app α hc h

end AlgebraicGeometry.Scheme.Hom
