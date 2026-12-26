/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# Epimorphisms of line bundles

An invertible sheaf has no proper invertible quotient. This is the rank-one case of
`AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_epi_of_rank_le`. The same holds for the direct images
of invertible sheaves along a preimmersion, since direct image is fully faithful there.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- An epimorphism between invertible sheaves is an isomorphism. -/
theorem Hom.isIso_of_epi_of_isInvertible {X : Scheme.{u}} {M N : X.Modules}
    [SheafOfModules.isInvertible X M] [SheafOfModules.isInvertible X N] (φ : M ⟶ N) [Epi φ] :
    IsIso φ := by
  have hM := X.isInvertible_le_isFiniteLocallyFree M ‹_›
  have hN := X.isInvertible_le_isFiniteLocallyFree N ‹_›
  refine isIso_of_epi_of_rank_le (E := ⟨M, hM⟩) (F := ⟨N, hN⟩) φ fun x ↦ le_of_eq ?_
  rw [(FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨M, hM⟩).mp ‹_› x,
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨N, hN⟩).mp ‹_› x]

/-- An epimorphism between the direct images of two invertible sheaves along a preimmersion is an
isomorphism. -/
theorem Hom.isIso_of_epi_pushforward_of_isInvertible {S Z : Scheme.{u}} {γ : S ⟶ Z}
    [IsPreimmersion γ] {L L' : S.Modules} [SheafOfModules.isInvertible S L]
    [SheafOfModules.isInvertible S L'] (c : (pushforward γ).obj L ⟶ (pushforward γ).obj L')
    [Epi c] : IsIso c := by
  obtain ⟨d, rfl⟩ := (pushforward γ).map_surjective c
  have : Epi d := (pushforward γ).epi_of_epi_map ‹_›
  have := isIso_of_epi_of_isInvertible d
  infer_instance

end AlgebraicGeometry.Scheme.Modules
