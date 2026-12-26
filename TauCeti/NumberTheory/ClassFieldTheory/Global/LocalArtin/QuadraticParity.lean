/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula
public import TauCeti.FieldTheory.Galois.Basic

/-!
# Parity of infinite ramification in quadratic extensions

For a quadratic extension unramified at all finite primes, the product formula at −1
forces an even number of infinite places to ramify. If the upper field is totally
complex, this implies that the absolute degree of the base is even.
-/

public section

namespace TauCeti.ClassFieldTheory

open _root_.NumberField _root_.NumberField.InfinitePlace
open IsDedekindDomain Algebra.IsQuadraticExtension
open scoped _root_.NumberField

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]

open Classical in
/-- A quadratic extension unramified at all finite primes ramifies at an even number
of infinite places. -/
theorem even_card_ramifiedInfinitePlaces_of_isQuadraticExtension_of_unramified
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Even (Finset.univ.filter fun v : InfinitePlace K ↦ ¬ v.IsUnramifiedIn L).card := by
  have h := finprod_localArtinAt_mul_prod_infiniteLocalArtinAt_eq_one K L (-1)
  -- At every finite place, −1 is a unit.
  have hf (v : HeightOneSpectrum (𝓞 K)) : localArtinAt K L v
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (-1)) = 1 := by
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    have := hur w
    apply localArtinAt_eq_one_of_normalizedValuation_eq_one _ w
    simp
  rw [finprod_eq_one_of_forall_eq_one hf, one_mul] at h
  let χ := Group.Abelianization.lift (quadraticCharacter K L)
  -- Only ramified infinite places contribute a minus sign.
  have hi (v : InfinitePlace K) : χ (infiniteLocalArtinAt K L v
      (Units.map (algebraMap K v.Completion).toMonoidHom (-1))) =
        if ¬ v.IsUnramifiedIn L then -1 else 1 := by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
    split_ifs with hv
    · have hw := isUnramifiedIn_comap.mp hv
      rw [infiniteLocalArtinAt_eq_one_of_isUnramified _ w hw, map_one]
    · have hw : w.IsRamified K := isUnramifiedIn_comap.not.mp hv
      rw [infiniteLocalArtinAt_eq_complexConjugationAt _ w hw (by simp)]
      exact (Group.Abelianization.lift_apply_of _ _).trans
        ((quadraticCharacter_eq_neg_one_iff K L).mpr
          (NumberField.complexConjugationAt_ne_one K w hw))
  have hχ := congrArg χ h
  rw [map_prod, map_one] at hχ
  simp only [hi, ← Finset.prod_filter, Finset.prod_const] at hχ
  exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hχ

/-- If a totally complex quadratic extension is unramified at all finite places, the
absolute degree of the base is even. This is the parity obstruction of Andreatta, Goren,
Howard and Madapusi Pera, Lemma 9.5.4, allowing complex places of the base. -/
theorem even_finrank_of_isQuadraticExtension_of_isTotallyComplex_of_unramified
    [IsTotallyComplex L]
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Even (Module.finrank ℚ K) := by
  classical
  have h := even_card_ramifiedInfinitePlaces_of_isQuadraticExtension_of_unramified hur
  have hr (v : InfinitePlace K) : ¬ v.IsUnramifiedIn L ↔ v.IsReal := by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
    rw [isUnramifiedIn_comap, not_isUnramified_iff, and_iff_right (IsTotallyComplex.isComplex w)]
  simp only [hr, ← Fintype.card_subtype] at h
  rw [← card_add_two_mul_card_eq_rank]
  exact h.add (even_two_mul _)

end TauCeti.ClassFieldTheory
