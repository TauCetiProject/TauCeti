/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Functor.MapBijective

/-!
# Base change of maps to relatively affine schemes

This variant of `TauCeti.AlgebraicGeometry.overPullback_map_bijective_of_isIso_appTop`
allows an arbitrary base. We use `IsPullback.bijective_over_pullback_map_iff` to
work over the affine source of the maps.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

/-- Over an arbitrary base, base change is bijective on maps from an affine test scheme
to a relatively affine scheme if it induces an isomorphism on the test scheme's global
functions. The target becomes affine after pullback to the test scheme. -/
theorem overPullback_map_bijective_of_isAffineHom_of_isIso_appTop {S T : Scheme.{u}} (j : T ⟶ S)
    {Y Y' : Over S} [IsAffine Y.left] [IsAffineHom Y'.hom]
    (h : IsIso (Limits.pullback.fst Y.hom j).appTop) :
    Function.Bijective (fun g : Y ⟶ Y' ↦ (Over.pullback j).map g) := by
  let e := pullback.fst Y.hom j
  let U := Over.mk (𝟙 Y.left)
  -- Regard Y as the identity test object over itself and pull the target back to Y.
  let i : Y ≅ (Over.map Y.hom).obj U := Over.isoMk (Iso.refl _) (by simp [U])
  refine ((Over.pullback j).map_bijective_iff_of_iso i (Iso.refl Y')).mp ?_
  refine ((IsPullback.of_hasPullback Y.hom j).bijective_over_pullback_map_iff Y' U).mp ?_
  have ha : IsAffine (pullback Y'.hom Y.hom) := isAffine_of_isAffineHom (pullback.snd _ _)
  have : IsAffine ((Over.pullback Y.hom).obj Y').left := ha
  apply overPullback_map_bijective_of_isIso_appTop e
  -- The second projection is an isomorphism since we pulled back the identity.
  have he : pullback.fst (𝟙 Y.left) e = pullback.snd (𝟙 Y.left) e ≫ e :=
    (Category.comp_id _).symm.trans pullback.condition
  -- U.hom is the identity by definition of Over.mk.
  change IsIso (pullback.fst (𝟙 Y.left) e).appTop
  rw [he, Scheme.Hom.comp_appTop]
  have : IsIso e.appTop := h
  have : IsIso (pullback.snd (𝟙 Y.left) e).appTop :=
    Scheme.Γ.map_isIso (pullback.snd (𝟙 Y.left) e).op
  infer_instance

end TauCeti.AlgebraicGeometry
