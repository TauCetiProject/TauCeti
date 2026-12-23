/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import Mathlib.CategoryTheory.Limits.Opposites
import TauCeti.Algebra.Category.Grp.FilteredColimits

/-!
# Picard groups over cofiltered limits of schemes

The Picard group of a cofiltered limit with affine transitions and a quasi-compact
quasi-separated stage is the filtered colimit of the Picard groups. The comparison
uses `IsLimit.exists_lineBundleClass_pullback_eq` and
`IsLimit.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq`. These rely on
`IsLimit.exists_pullback_obj_iso_of_invertibleSheaf` and
`IsLimit.exists_lineBundleClass_pullback_eq_pullback` for invertible-module descent
and equality at a finite stage.

## References

* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR),
  for descent of invertible modules and of isomorphisms.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

universe u

noncomputable section

variable {I : Type u} [Category.{u} I] [hI : IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [hD : ∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D}

/-- The Picard groups at the stages form the Picard group of a cofiltered limit
with affine transitions and a quasi-compact quasi-separated stage. -/
def isColimitLineBundleClassFunctor (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)] :
    IsColimit (lineBundleClassFunctor.mapCocone c.op) := by
  apply TauCeti.CommGrpCat.isColimitOfJointlySurjective
  · intro a
    obtain ⟨i, b, hb⟩ := hc.exists_lineBundleClass_pullback_eq i₀ a
    refine ⟨Opposite.op i, b, ?_⟩
    exact (lineBundleClassFunctor_map_apply (c.π.app i).op b).trans hb
  · intro i j a b hab
    have hi := lineBundleClassFunctor_map_apply (c.π.app i.unop).op a
    have hj := lineBundleClassFunctor_map_apply (c.π.app j.unop).op b
    obtain ⟨k, f, g, he⟩ :=
      hc.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq i₀ (hi.symm.trans (hab.trans hj))
    refine ⟨Opposite.op k, f.op, g.op, ?_⟩
    exact (lineBundleClassFunctor_map_apply (D.map f).op a).trans
      (he.trans (lineBundleClassFunctor_map_apply (D.map g).op b).symm)

end

end CategoryTheory.Limits.IsLimit

namespace TauCeti.AlgebraicGeometry

universe u

variable {I : Type u} [Category.{u} I] [hI : IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [hD : ∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

include hI hD in
/-- Pullback of line-bundle classes preserves the colimit opposite a cofiltered diagram
with affine transitions and a quasi-compact quasi-separated stage. -/
theorem preservesColimit_lineBundleClassFunctor (i₀ : I)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)] :
    PreservesColimit D.op lineBundleClassFunctor where
  preserves hc :=
    ⟨IsLimit.isColimitLineBundleClassFunctor (D := D) (isLimitConeUnopOfCocone D.op hc) i₀⟩

end TauCeti.AlgebraicGeometry
