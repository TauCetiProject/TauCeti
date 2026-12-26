/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# Epimorphisms of line bundles

An invertible sheaf has no proper invertible quotient. This is the rank-one case of
`AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_epi_of_rank_le`. The same holds for the direct images
of invertible sheaves along an immersion, since direct image is fully faithful there.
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

/-- An epimorphism between the direct images of two invertible sheaves along an immersion is an
isomorphism. -/
theorem Hom.isIso_of_epi_pushforward_of_isInvertible {S Z : Scheme.{u}} {γ : S ⟶ Z}
    [IsImmersion γ] {L L' : S.Modules} [SheafOfModules.isInvertible S L]
    [SheafOfModules.isInvertible S L'] (c : (pushforward γ).obj L ⟶ (pushforward γ).obj L')
    [Epi c] : IsIso c := by
  -- Write `γ = i ≫ j` with `i` a closed and `j` an open immersion. As `j_*` is full and the counit
  -- of `i` at `L` is invertible, `c` is the direct image of a morphism `d : L ⟶ L'`.
  obtain ⟨d, rfl⟩ : ∃ d : L ⟶ L', (pushforward γ).map d = c := by
    obtain ⟨W, i, j, _, _, rfl⟩ := IsImmersion.isImmersion_iff_exists.mp ‹IsImmersion γ›
    let α := pushforwardComp i j
    obtain ⟨e, he⟩ := (pushforward j).map_surjective (α.hom.app L ≫ c ≫ α.inv.app L')
    let adj := pullbackPushforwardAdjunction i
    have : IsIso (adj.counit.app L) := isIso_counit_app_of_isClosedImmersion i L
    let d : L ⟶ L' := inv (adj.counit.app L) ≫ (adj.homEquiv _ _).symm e
    have hd : (pushforward i).map d = e := by
      apply (adj.homEquiv _ _).symm.injective
      simp [d, Adjunction.homEquiv_counit]
    refine ⟨d, ?_⟩
    rw [← cancel_epi (α.hom.app L), ← α.hom.naturality, Functor.comp_map, hd, he, Category.assoc,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have : Epi d := (pushforward γ).epi_of_epi_map ‹_›
  have := isIso_of_epi_of_isInvertible d
  infer_instance

end AlgebraicGeometry.Scheme.Modules
