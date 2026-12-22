/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.Spectrum.Prime.Rank.Surjective

/-!
# Epimorphisms of finite locally free sheaves

An epimorphism `E ⟶ F` of finite locally free sheaves on a scheme is an isomorphism as soon as
the rank of `E` is nowhere greater than the rank of `F`. In particular an epimorphism between
finite locally free sheaves of the same rank is an isomorphism.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I* (1971),
  Chapitre 0, Corollaire 5.5.7, for equal ranks on the stalks of a locally ringed space.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- An epimorphism `E ⟶ F` of finite locally free sheaves is an isomorphism if the rank of `E` is
at most the rank of `F` at every point, in particular if the two ranks are equal. -/
theorem Hom.isIso_of_epi_of_rank_le {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    (φ : E.obj ⟶ F.obj) [Epi φ] (h : ∀ x, E.rank x ≤ F.rank x) : IsIso φ := by
  have := E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property
  have := F.obj.isQuasicoherent_of_isFiniteLocallyFree F.property
  refine Hom.isIso_of_bijective_app φ (U := fun U : X.affineOpens ↦ U.val)
    (fun U ↦ U.property) (iSup_affineOpens_eq_top X) fun U ↦ ?_
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U U.property
  obtain ⟨_, _⟩ := F.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 F.property U U.property
  have hφ := φ.appₗ_surjective_of_epi_of_isAffineOpen U U.property
  rw [← Hom.coe_appₗ]
  refine Module.bijective_of_surjective_of_rankAtStalk_eq hφ fun m _ ↦
    le_antisymm ?_ ((φ.appₗ U).rankAtStalk_le_of_surjective hφ _)
  rw [E.rankAtStalk_sections U.property, F.rankAtStalk_sections U.property]
  exact h _

end AlgebraicGeometry.Scheme.Modules
