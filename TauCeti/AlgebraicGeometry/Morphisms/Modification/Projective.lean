/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Integral projective modifications

Chow's lemma (`TauCeti.AlgebraicGeometry.exists_projectiveModification`) dominates a proper scheme
over a Noetherian ring by a modification that is projective, but possibly not reduced. Passing to
the reduced structure, for an integral proper scheme `X` the modification can be chosen integral
(`TauCeti.AlgebraicGeometry.exists_isIntegral_projectiveModification`), so that it has the function
field of `X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.IsModification.comp_of_isClosedImmersion`: a modification of a reduced
  scheme stays one after composition with a surjective closed immersion into its source, for
  instance the reduced structure of the source.
* `TauCeti.AlgebraicGeometry.exists_isIntegral_projectiveModification`: Chow's lemma for integral
  schemes.

## References

* The Stacks Project, Section 30.18, *Chow's Lemma* (tag 0200).
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace TauCeti.AlgebraicGeometry

/-- If `p : X ⟶ Y` is a modification of a reduced scheme `Y` and `i : Z ⟶ X` is a surjective closed
immersion, for instance the inclusion of the reduced structure of `X`, then `p ∘ i` is a
modification. -/
theorem IsModification.comp_of_isClosedImmersion {X Y Z : Scheme.{u}} [IsReduced Y] (i : Z ⟶ X)
    [IsClosedImmersion i] [Surjective i] (p : X ⟶ Y) [IsModification p] :
    IsModification (i ≫ p) := by
  obtain ⟨U, hU, hpre, hiso⟩ := IsModification.exists_isIso_morphismRestrict (f := p)
  refine ⟨U, hU, ?_, ?_⟩
  · -- `i` is a homeomorphism
    exact hpre.preimage
      (i.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective i.surjective).isOpenMap
  · -- over `U` the source of `p` is reduced, so `i` is an isomorphism there
    have : IsReduced (p ⁻¹ᵁ U).toScheme := isReduced_of_isOpenImmersion (p ∣_ U)
    have : Surjective (i ∣_ p ⁻¹ᵁ U) := IsZariskiLocalAtTarget.restrict ‹_› _
    have h : IsIso (i ∣_ p ⁻¹ᵁ U) := isIso_of_isClosedImmersion_of_surjective _
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' h hiso

/-- **Chow's lemma for integral schemes.** An integral scheme proper over a Noetherian affine base
admits a surjective modification by an integral scheme projective over that base. -/
theorem exists_isIntegral_projectiveModification {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of R))) (p : Y ⟶ X),
      IsIntegral Y ∧ IsModification p ∧ Surjective p ∧ Y.IsProjectiveOver R ∧
        p.IsOver (Spec (.of R)) := by
  obtain ⟨X', _, p, _, _, _, hp⟩ := exists_projectiveModification (X ↘ Spec (.of R))
  let i := (vanishingIdeal (⊤ : Closeds X')).subschemeι
  let : (vanishingIdeal (⊤ : Closeds X')).subscheme.Over (Spec (.of R)) :=
    ⟨i ≫ X' ↘ Spec (.of R)⟩
  have : i.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p.IsOver (Spec (.of R)) := ⟨hp.symm⟩
  have : Surjective i := ⟨Set.range_eq_univ.mp <| by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_top]⟩
  have h := IsModification.comp_of_isClosedImmersion i p
  have := Scheme.Birational.irreducibleSpace (IsModification.birational (i ≫ p))
  exact ⟨_, inferInstance, i ≫ p, isIntegral_of_irreducibleSpace_of_isReduced _, h, inferInstance,
    Scheme.IsProjectiveOver.of_isClosedImmersion R i, inferInstance⟩

end TauCeti.AlgebraicGeometry
