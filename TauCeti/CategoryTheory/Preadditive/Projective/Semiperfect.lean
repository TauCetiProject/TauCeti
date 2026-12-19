/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
public import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Projective objects with semiperfect endomorphism rings

If idempotents split, a projective with semiperfect endomorphism ring is a finite biproduct of
projectives with local endomorphism rings. A nonzero map from such a projective to a simple object
restricts to a projective cover on one of the summands.

## References

* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Proposition 4.1, (2) implies (3).
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [IsIdempotentComplete C]

/-- A projective object with semiperfect endomorphism ring is a finite biproduct of projectives
with local endomorphism rings. -/
theorem exists_iso_biproduct_of_projective_of_isSemiperfectRing_end
    (X : C) [Projective X] [IsSemiperfectRing (End X)] :
    ∃ (n : ℕ) (P : Fin n → C), (∀ i, Projective (P i)) ∧
      (∀ i, IsLocalRing (End (P i))) ∧ Nonempty (X ≅ ⨁ P) := by
  obtain ⟨n, P, hloc, ⟨e⟩⟩ := exists_iso_biproduct_of_isSemiperfectRing_end X
  refine ⟨n, P, fun i ↦ ?_, hloc, ⟨e⟩⟩
  exact (((biproduct.bicone P).retract i).trans e.symm.retract).projective

/-- A nonzero morphism from a projective with semiperfect endomorphism ring to a simple
object yields a projective cover whose source is a retract of that projective. -/
theorem exists_retract_isEssentialEpi_of_ne_zero [HasEqualizers C] [HasImages C]
    {X S : C} [Projective X] [IsSemiperfectRing (End X)] [Simple S] {f : X ⟶ S} (hf : f ≠ 0) :
    ∃ (P : C) (_ : Nonempty (Retract P X)) (p : P ⟶ S), IsEssentialEpi p := by
  obtain ⟨n, P, hproj, hloc, ⟨e⟩⟩ := exists_iso_biproduct_of_projective_of_isSemiperfectRing_end X
  have hne : ∃ i, biproduct.ι P i ≫ e.inv ≫ f ≠ 0 := by
    by_contra! h
    apply hf
    apply (cancel_epi e.inv).1
    exact biproduct.hom_ext' _ _ (by simpa using h)
  obtain ⟨i, hi⟩ := hne
  have := hproj i
  have := hloc i
  have := epi_of_ne_zero_to_simple hi
  exact ⟨P i, ⟨((biproduct.bicone P).retract i).trans e.symm.retract⟩,
    _, isEssentialEpi_of_isLocalRing_end hi⟩

end TauCeti
