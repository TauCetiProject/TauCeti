/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Certificate.Evidence
public import TauCeti.FieldTheory.GaloisGroups.Quintic

/-!
# A generic symmetric quintic from two factorizations

A degree-preserving irreducible reduction of a quintic gives a transitive action.
A second good reduction with factor degrees `(1,1,1,2)` exhibits a transposition. In prime
degree these two facts force the full symmetric group, so the polynomial has label `5T5`.

## Main result

* `TauCeti.hasGaloisLabel_five_four_of_factorDegrees_five_and_one_one_one_two`:
  two factorizations certify the symmetric quintic label.
-/

public section
noncomputable section

open Polynomial

namespace TauCeti

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- An integral quintic with a degree-preserving irreducible reduction at one good
prime and factor degrees `(1,1,1,2)` at another good prime has Galois label `5T5`. -/
theorem hasGaloisLabel_five_four_of_factorDegrees_five_and_one_one_one_two
    {f : ℤ[X]} {p q : ℕ} (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hp : HasFactorDegrees f p {5}) (hq : HasFactorDegrees f q {1, 1, 1, 2}) :
    HasGaloisLabel (f.map (Int.castRingHom ℚ))
      (⟨4, by simp⟩ : TransitiveGroupIndex 5) := by
  have hirr : Irreducible (f.map (Int.castRingHom ℚ)) := hp.irreducible_map_rat hlc
  have hdeg : f.natDegree = 5 := by
    simpa using (hp.sum_eq_natDegree hlc).symm
  obtain ⟨hqprime, hgood, hfac⟩ := hq.exists_fact
  have hdegq : (f.map (Int.castRingHom (ZMod q))).natDegree = f.natDegree := by
    rw [← sum_factorDegrees_eq_natDegree_map, hfac, hdeg]
    decide
  have hlcq : ¬ (q : ℤ) ∣ f.leadingCoeff := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using
      (natDegree_map_eq_iff.mp hdegq).resolve_right (by omega)
  have htwo : (f.factorDegrees q).count 2 = 1 := by
    rw [hfac]
    decide
  have hodd : ∀ k ∈ f.factorDegrees q, k ≠ 2 → Odd k := by
    rw [hfac]
    intro k hk hne
    simp_all
  have hsurj := surjective_galActionHom_of_prime_natDegree hirr
    (hdeg ▸ Nat.prime_five) q hlcq
    ((isGoodPrime_iff f q).mp hgood) htwo hodd
  exact hasGaloisLabel_five_four_of_surjective_galActionHom
    (PerfectField.separable_of_irreducible hirr) hirr
    ((natDegree_map_eq_of_injective Int.cast_injective f).trans hdeg) hsurj

end TauCeti
