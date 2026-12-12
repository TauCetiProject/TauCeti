/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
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
    let e := lineBundleClassFunctorObjIso (Opposite.op c.pt)
    obtain ⟨i, b, hb⟩ := hc.exists_lineBundleClass_pullback_eq i₀ (e.hom a)
    let eᵢ := lineBundleClassFunctorObjIso (Opposite.op (D.obj i))
    refine ⟨Opposite.op i, eᵢ.inv b, (CommGrpCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
    rw [Functor.mapCocone_ι_app, lineBundleClassFunctor_map_apply]
    simpa [eᵢ] using hb
  · intro i j a b hab
    let e := lineBundleClassFunctorObjIso (Opposite.op c.pt)
    have h := congrArg (fun x ↦ e.hom x) hab
    have hi := lineBundleClassFunctor_map_apply (c.π.app i.unop).op a
    have hj := lineBundleClassFunctor_map_apply (c.π.app j.unop).op b
    obtain ⟨k, f, g, he⟩ :=
      hc.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq i₀ (hi.symm.trans (h.trans hj))
    let eₖ := lineBundleClassFunctorObjIso (Opposite.op (D.obj k))
    refine ⟨Opposite.op k, f.op, g.op, (CommGrpCat.mono_iff_injective eₖ.hom).mp inferInstance ?_⟩
    exact (lineBundleClassFunctor_map_apply (D.map f).op a).trans
      (he.trans (lineBundleClassFunctor_map_apply (D.map g).op b).symm)

include hI hD in
/-- Pullback of line-bundle classes preserves the colimit opposite a cofiltered diagram
with affine transitions and a quasi-compact quasi-separated stage. -/
theorem preservesColimitLineBundleClassFunctor (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)] :
    PreservesColimit D.op lineBundleClassFunctor :=
  preservesColimit_of_preserves_colimit_cocone hc.op (hc.isColimitLineBundleClassFunctor i₀)

end

end CategoryTheory.Limits.IsLimit
