/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import TauCeti.AlgebraicGeometry.Sites.Etale.AffineSourceTopology

import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Base change of covers on the affine-source étale site

The affine-source subcategory of the small étale site is closed under pullbacks.
An affine morphism induces a functor on these subcategories that preserves pullbacks
and covering sieves, and thus preserves 1-hypercovers.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

universe u

/-- Pullbacks of affine-source étale objects again have affine source. -/
instance (X : Scheme.{u}) : (X.affineEtaleSource).IsClosedUnderLimitsOfShape WalkingCospan where
  limitsOfShape_le U := by
    rintro ⟨L⟩
    let F := Scheme.Etale.forget X ⋙ Over.forget X
    let t := F.mapCone L.cone
    have ht := isLimitOfPreserves F L.isLimit
    have hc := IsLimit.equivOfNatIsoOfIso (diagramIsoCospan _) _ _ (PullbackCone.isoMk t) ht
    have hleft : IsAffine ((L.diag ⋙ F).obj WalkingCospan.left) :=
      L.prop_diag_obj WalkingCospan.left
    have hright : IsAffine ((L.diag ⋙ F).obj WalkingCospan.right) :=
      L.prop_diag_obj WalkingCospan.right
    have hone : IsAffine ((L.diag ⋙ F).obj WalkingCospan.one) :=
      L.prop_diag_obj WalkingCospan.one
    have : IsAffineHom ((L.diag ⋙ F).map WalkingCospan.Hom.inr) :=
      isAffineHom_of_isAffine _
    exact IsAffine.of_isPullback (IsPullback.of_isLimit hc)

/-- Base change along an affine morphism preserves pairwise pullbacks of affine sources. -/
instance Hom.preservesPullbacks_affineEtaleSourceBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] : PreservesLimitsOfShape WalkingCospan f.affineEtaleSourceBaseChange := by
  have : PreservesLimitsOfShape WalkingCospan
      (f.affineEtaleSourceBaseChange ⋙ X.affineEtaleSource.ι) :=
    preservesLimitsOfShape_of_natIso f.affineEtaleSourceBaseChangeCompιIso.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ X.affineEtaleSource.ι

/-- Base change along an affine morphism preserves covering sieves on affine sources. -/
theorem Hom.coverPreserving_affineEtaleSourceBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    CoverPreserving Y.affineEtaleSourceTopology X.affineEtaleSourceTopology
      f.affineEtaleSourceBaseChange := by
  let e := f.affineEtaleSourceBaseChangeCompιIso
  have h := (Functor.IsDenseSubsite.coverPreserving Y.affineEtaleSourceTopology
    Y.smallEtaleTopology Y.affineEtaleSource.ι).comp _ _
    f.coverPreserving_smallEtaleBaseChange
  constructor
  intro U R hR
  rw [← X.affineEtaleSource.ι.functorPushforward_mem_iff X.affineEtaleSourceTopology
    X.smallEtaleTopology, ← Sieve.functorPushforward_comp]
  apply X.smallEtaleTopology.superset_covering _
    (X.smallEtaleTopology.pullback_stable (e.hom.app U) (h.cover_preserve hR))
  intro W g hg
  obtain ⟨V, v, w, hv, hw⟩ := hg
  refine ⟨V, v, w ≫ e.inv.app V, hv, Eq.symm ?_⟩
  calc
    _ = (w ≫ (Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange).map v) ≫ e.inv.app U := by
      rw [Category.assoc, ← e.inv.naturality, ← Category.assoc]
    _ = g := by rw [← hw, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- Affine-source base change preserves étale 1-hypercovers. -/
instance Hom.preservesOneHypercovers_affineEtaleSourceBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    f.affineEtaleSourceBaseChange.PreservesOneHypercovers.{u} Y.affineEtaleSourceTopology
      X.affineEtaleSourceTopology :=
  Functor.PreservesOneHypercovers.of_coverPreserving f.coverPreserving_affineEtaleSourceBaseChange

end AlgebraicGeometry.Scheme
