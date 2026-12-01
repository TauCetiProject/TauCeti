/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TauCeti.AlgebraicGeometry.Limits.Affine.SpreadOut
public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange

import TauCeti.RingTheory.RingHom.Etale

/-!
# Affine étale objects over affine inverse limits

Every affine object of the small étale site of a cofiltered limit of affine schemes is
obtained from an affine étale object at a stage. The comparison is an isomorphism over
the limit in the small étale category.

## References

* [Stacks Project, Lemma 32.8.10](https://stacks.math.columbia.edu/tag/07RP)
* [Stacks Project, Lemma 59.51.2](https://stacks.math.columbia.edu/tag/0EYL)
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.AffineEtale

universe u

/-- An affine étale object over the limit of a cofiltered system of affine schemes descends
to an affine étale object over a stage. -/
theorem exists_baseChange_iso_of_isLimit {J : Type u} [SmallCategory J] [IsCofiltered J]
    {D : J ⥤ Scheme.{u}} [∀ j, IsAffine (D.obj j)] {c : Cone D}
    (U : c.pt.AffineEtale) (hc : IsLimit c) :
    ∃ (j : J) (V : (D.obj j).AffineEtale), Nonempty
      (((c.π.app j).smallEtaleBaseChange.obj ((AffineEtale.Spec (D.obj j)).obj V)) ≅
        (AffineEtale.Spec c.pt).obj U) := by
  let W := (AffineEtale.Spec c.pt).obj U
  let f : Spec U.left.unop ⟶ c.pt := U.hom
  have hEt : Etale f := W.prop
  obtain ⟨j, Y, hY, g, hg, k, sq⟩ :=
    D.exists_isPullback_of_hasRingHomProperty_of_isAffine c hc (@Etale) f hEt
  let V : (D.obj j).AffineEtale := AffineEtale.mk (Y.isoSpec.inv ≫ g)
  have sq' : IsPullback (k ≫ Y.isoSpec.hom) f (Y.isoSpec.inv ≫ g) (c.π.app j) :=
    sq.of_iso (Iso.refl _) Y.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  let V' := (AffineEtale.Spec (D.obj j)).obj V
  let hbase := (c.π.app j).isPullback_smallEtaleBaseChange_obj V'
  let e := hbase.isoIsPullback _ _ sq'
  refine ⟨j, V, ⟨MorphismProperty.Over.isoMk e ?_⟩⟩
  exact hbase.isoIsPullback_hom_snd _ _ sq'

end AlgebraicGeometry.Scheme.AffineEtale
