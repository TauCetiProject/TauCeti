/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Whiskering
import TauCeti.Algebra.Category.Grp.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Picard
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Relative Picard sections over limits

For a quasi-compact quasi-separated morphism of schemes, the relative Picard presheaf
sends a cofiltered limit with affine transitions and a quasi-compact quasi-separated
stage to a filtered colimit. The comparison uses the pointwise cokernel of the absolute
Picard groups of the test schemes and their base changes. Absolute continuity is supplied
by `IsLimit.isColimitLineBundleClassFunctor`, using
`IsLimit.exists_lineBundleClass_pullback_eq` and
`IsLimit.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq`.
The comparison for rigidified classes uses `rigidifiedPicardFunctorIso`.

For a test scheme affine over a Noetherian base, the approximation supplied by
`CategoryTheory.Over.exists_isLimit_noetherian_of_isAffineHom` gives Noetherian stages
to which the relative comparison applies.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, p. 15 of the preprint, for reduction to Noetherian tests.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace CategoryTheory.Limits.IsLimit

local instance : PreservesFilteredColimitsOfSize.{u, u} (forget CommGrpCat.{u + 1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1}
    (forget CommGrpCat.{u + 1})

variable {S X : Scheme.{u}} (f : X ⟶ S) [hqc : QuasiCompact f] [hqs : QuasiSeparated f]
  {I : Type u} [SmallCategory I] [hI : IsCofiltered I] {D : I ⥤ Over S} {c : Cone D}
  [hD : ∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g).left]

/-- For a quasi-compact quasi-separated family, the relative Picard presheaf sends a
cofiltered limit with affine transitions and a quasi-compact quasi-separated stage to a colimit. -/
def isColimitRelativePicardPresheaf (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left] :
    IsColimit ((relativePicardPresheaf f).mapCocone c.op) := by
  have : IsConnected I := IsCofiltered.isConnected I
  let hS := isLimitOfPreserves (Over.forget S) hc
  let hX := isLimitOfPreserves (Over.pullback f ⋙ Over.forget X) hc
  let β := TauCeti.CommGrpCat.trivialNatTrans (basePicardPresheaf S) (baseChangePicardPresheaf f)
  have hcofork (T : (Over S)ᵒᵖ)
      (g : (basePicardPresheaf S).obj T ⟶ (baseChangePicardPresheaf f).obj T)
      (w : (basePicardToBaseChange f).app T ≫ (baseChangePicardToRelative f).app T =
        g ≫ (baseChangePicardToRelative f).app T) (hg : g = 1) :
      IsColimit (Cofork.ofπ _ w) := by
    subst g
    exact isColimitRelativePicardCofork f T
  refine TauCeti.isColimitOfIsColimitCofork
    (α := Functor.whiskerLeft D.op (basePicardToBaseChange f))
    (β := Functor.whiskerLeft D.op β)
    (π := Functor.whiskerLeft D.op (baseChangePicardToRelative f))
    (f := (basePicardToBaseChange f).app (Opposite.op c.pt))
    (g := β.app (Opposite.op c.pt))
    (p := (baseChangePicardToRelative f).app (Opposite.op c.pt))
    (w := fun i ↦ by simp [β]) (wp := by simp [β])
    (fun i ↦ ?_)
    (hS.isColimitLineBundleClassFunctor i₀) (hX.isColimitLineBundleClassFunctor i₀)
    (fun i ↦ (basePicardToBaseChange f).naturality (c.op.ι.app i))
    (fun i ↦ β.naturality (c.op.ι.app i))
    (fun i ↦ (baseChangePicardToRelative f).naturality (c.op.ι.app i))
    ?_
  · exact hcofork (D.op.obj i) _ _ (by simp [β])
  · exact hcofork (Opposite.op c.pt) _ _ (by simp [β])

/-- When a quasi-compact quasi-separated family has a section, rigidified Picard classes
preserve the same colimit as relative Picard classes. -/
def isColimitRigidifiedPicardFunctor (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left]
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    IsColimit ((rigidifiedPicardFunctor f x₀ hx₀).mapCocone c.op) :=
  IsColimit.mapCoconeEquiv (rigidifiedPicardFunctorIso f x₀ hx₀).symm
    (hc.isColimitRelativePicardPresheaf f i₀)

end CategoryTheory.Limits.IsLimit

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S) [hqc : QuasiCompact f] [hqs : QuasiSeparated f]
  {I : Type u} [SmallCategory I] [hI : IsCofiltered I] {D : I ⥤ Over S}
  [hD : ∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g).left]

include hqc hqs hI hD in
/-- Relative Picard classes preserve the colimit opposite a cofiltered diagram with affine
transitions and one quasi-compact quasi-separated stage. -/
theorem preservesColimit_relativePicardPresheaf (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left] :
    PreservesColimit D.op (relativePicardPresheaf f) where
  preserves hc :=
    ⟨IsLimit.isColimitRelativePicardPresheaf f (D := D) (isLimitConeUnopOfCocone D.op hc) i₀⟩

include hqc hqs hI hD in
/-- With a section of the family, the rigidified Picard functor preserves the same colimit. -/
theorem preservesColimit_rigidifiedPicardFunctor (i₀ : I)
    [CompactSpace (D.obj i₀).left] [QuasiSeparatedSpace (D.obj i₀).left]
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    PreservesColimit D.op (rigidifiedPicardFunctor f x₀ hx₀) where
  preserves hc :=
    ⟨IsLimit.isColimitRigidifiedPicardFunctor f (D := D)
      (isLimitConeUnopOfCocone D.op hc) i₀ x₀ hx₀⟩

end TauCeti.AlgebraicGeometry
