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

Let `E ⟶ F` be an epimorphism of finite locally free sheaves. The rank of `F` is at most the rank of
`E` at every point, since on stalks the map is a surjection of finite free modules. If the ranks
agree, the map is bijective on stalks, hence an isomorphism.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- The target of an epimorphism of finite locally free sheaves has at most the rank of the
source at every point. -/
theorem Hom.rank_le_of_epi {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ F.obj)
    [Epi φ] (x : X) : F.rank x ≤ E.rank x := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (φ.stalkₗ_surjective_of_epi x)

/-- An epimorphism of finite locally free sheaves whose source has at most the rank of its target
is an isomorphism. -/
theorem Hom.isIso_of_epi_of_rank_le {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    (φ : E.obj ⟶ F.obj) [Epi φ] (h : ∀ x, E.rank x ≤ F.rank x) : IsIso φ := by
  refine φ.isIso_iff_forall_bijective_stalkₗ.mpr fun x ↦ ?_
  have hφ := φ.stalkₗ_surjective_of_epi x
  have hrk : Module.finrank (X.presheaf.stalk x) (E.obj.presheaf.stalk x) =
      Module.finrank (X.presheaf.stalk x) (F.obj.presheaf.stalk x) := by
    simpa using (h x).antisymm (φ.rank_le_of_epi x)
  exact OrzechProperty.bijective_of_surjective_of_injective
    (LinearEquiv.ofFinrankEq _ _ hrk).toLinearMap (φ.stalkₗ x) (LinearEquiv.injective _) hφ

end AlgebraicGeometry.Scheme.Modules
