/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.CrossLevel

/-!
# Primitive associates from the prime Hecke eigenvalues

For good Hecke eigenforms at arbitrary positive levels, the eigenvalues at almost all
common good primes determine the conductor and primitive associate. This is the
primitive-form criterion of Miyake, *Modular Forms*, Theorem 4.6.19 and Corollary 4.6.20.

An oldform can have first Fourier coefficient zero. We therefore compare eigenvalues on
the original forms with Fourier coefficients on their normalized primitive associates.
Cross-level strong multiplicity one for newforms recovers the nebentypes without using
eigenvalues at prime squares.
-/

public section

open ZMod

namespace HeckeRing.GL2.EigenformAwayFromLevel

variable {N M L : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-- Agreement of prime eigenvalues away from a common multiple of the levels and a finite
exceptional set forces the nebentypes to agree when pulled back to that multiple. -/
theorem χ_comp_unitsMap_eq_of_forall_notMem_prime_eigenvalue_eq
    (f : EigenformAwayFromLevel N k) (g : EigenformAwayFromLevel M k)
    (hNL : N ∣ L) (hML : M ∣ L) {S : Finset ℕ}
    (h : ∀ (p : ℕ) (hp : p.Prime) (hpL : p.Coprime L), p ∉ S →
      f.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right hNL) =
        g.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right hML)) :
    f.χ.comp (unitsMap hNL) = g.χ.comp (unitsMap hML) := by
  rw [← f.primitiveAssociate_χ_comp_unitsMap_of_dvd hNL (f.conductor_dvd.trans hNL),
    ← g.primitiveAssociate_χ_comp_unitsMap_of_dvd hML (g.conductor_dvd.trans hML)]
  refine Newform.χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq
    _ _ _ _ (S := S) fun p hp hpL hpS ↦ ?_
  exact (f.qExpansion_coeff_primitiveAssociate ⟨p, hp.pos⟩ (hpL.coprime_dvd_right hNL)).trans
    ((h p hp hpL hpS).trans
      (g.qExpansion_coeff_primitiveAssociate ⟨p, hp.pos⟩ (hpL.coprime_dvd_right hML)).symm)

/-- Two good Hecke eigenforms of the same weight have the same conductor and primitive
associate exactly when their eigenvalues agree at all but finitely many common good primes.
Neither normalization nor compatibility of nebentypes is required. -/
theorem conductor_eq_and_coe_primitiveAssociate_eq_iff_exists_finset_prime
    (f : EigenformAwayFromLevel N k) (g : EigenformAwayFromLevel M k) :
    (f.conductor = g.conductor ∧
        ⇑f.primitiveAssociate.toCuspForm = ⇑g.primitiveAssociate.toCuspForm) ↔
      ∃ S : Finset ℕ, ∀ (p : ℕ) (hp : p.Prime) (hpN : p.Coprime N) (hpM : p.Coprime M),
        p ∉ S → f.eigenvalue ⟨p, hp.pos⟩ hpN = g.eigenvalue ⟨p, hp.pos⟩ hpM := by
  constructor
  · exact fun h ↦ ⟨∅, fun p hp hpN hpM _ ↦
      eigenvalue_eq_of_coe_primitiveAssociate_eq h.2 ⟨p, hp.pos⟩ hpN hpM⟩
  · rintro ⟨S, h⟩
    refine f.conductor_eq_and_coe_primitiveAssociate_eq_of_forall_notMem_prime_eigenvalue_eq
      g (dvd_mul_right N M) (dvd_mul_left M N) ?_ h
    exact f.χ_comp_unitsMap_eq_of_forall_notMem_prime_eigenvalue_eq g _ _ (S := S)
      fun p hp hpL ↦ h p hp (hpL.coprime_dvd_right (dvd_mul_right N M))
        (hpL.coprime_dvd_right (dvd_mul_left M N))

end HeckeRing.GL2.EigenformAwayFromLevel
