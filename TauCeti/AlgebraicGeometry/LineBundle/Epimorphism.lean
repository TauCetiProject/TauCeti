/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# Epimorphisms of line bundles

An invertible sheaf has no proper invertible quotient. This is the rank-one case of
`AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_epi_of_rank_le`. The same holds for the direct images
of invertible sheaves along a closed immersion, since direct image is fully faithful there.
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

/-- An epimorphism between the direct images of two invertible sheaves along a closed immersion is
an isomorphism. -/
theorem Hom.isIso_of_epi_pushforward_of_isInvertible {S Z : Scheme.{u}} {γ : S ⟶ Z}
    [IsClosedImmersion γ] {L L' : S.Modules} [SheafOfModules.isInvertible S L]
    [SheafOfModules.isInvertible S L'] (c : (pushforward γ).obj L ⟶ (pushforward γ).obj L')
    [Epi c] : IsIso c := by
  let adj := pullbackPushforwardAdjunction γ
  have : IsIso (adj.counit.app L) := isIso_counit_app_of_isClosedImmersion γ L
  -- As the counit at `L` is invertible, `c` is the direct image of a morphism `d : L ⟶ L'`.
  let d : L ⟶ L' := inv (adj.counit.app L) ≫ (adj.homEquiv _ _).symm c
  have hd : (pushforward γ).map d = c := by
    apply (adj.homEquiv _ _).symm.injective
    simp [d, Adjunction.homEquiv_counit]
  have : Epi d := (pushforward γ).epi_of_epi_map (by rwa [hd])
  have := isIso_of_epi_of_isInvertible d
  rw [← hd]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
