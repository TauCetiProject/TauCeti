/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Epimorphisms of finite locally free sheaves

An epimorphism `E ⟶ F` of finite locally free sheaves is an isomorphism as soon as the rank of `E`
is at most the rank of `F` at every point: on stalks it is a surjection of finite free modules of
the same rank over a local ring, hence bijective.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

/-- An epimorphism of finite locally free sheaves whose source has at most the rank of its target
is an isomorphism. -/
theorem isIso_of_epi_of_rank_le {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    (φ : E.obj ⟶ F.obj) [Epi φ] (h : ∀ x, E.rank x ≤ F.rank x) : IsIso φ := by
  refine φ.isIso_iff_forall_bijective_stalkₗ.mpr fun x ↦ ?_
  have hφ := φ.stalkₗ_surjective_of_epi x
  have hrk : Module.finrank (X.presheaf.stalk x) (E.obj.presheaf.stalk x) =
      Module.finrank (X.presheaf.stalk x) (F.obj.presheaf.stalk x) :=
    le_antisymm (by simpa using h x) (LinearMap.finrank_le_finrank_of_surjective hφ)
  exact OrzechProperty.bijective_of_surjective_of_injective
    (LinearEquiv.ofFinrankEq _ _ hrk).toLinearMap (φ.stalkₗ x) (LinearEquiv.injective _) hφ

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
