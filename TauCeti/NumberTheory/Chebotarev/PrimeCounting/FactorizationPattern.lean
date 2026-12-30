/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
public import TauCeti.NumberTheory.NumberField.Frobenius.CycleType
import TauCeti.FieldTheory.GaloisGroups.CycleTypes.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# The Frobenius density theorem for factorization patterns

Let `f` be an integer polynomial that is separable over `ℚ`. For a prime `p` modulo which `f` is
separable, the *factorization pattern* of `f` modulo `p` is the multiset
`Polynomial.factorDegrees f p` of the degrees of the irreducible factors of `f` modulo `p`. The
theorem of Frobenius says that the primes with a prescribed pattern `lam` have a natural density,
equal to the proportion of the elements of the Galois group of `f` over `ℚ` whose permutation of
the roots of `f` has full cycle type `lam` (cycle lengths, with one part `1` for each fixed root).
The polynomial `f` need be neither monic nor irreducible.

Away from the finitely many primes that ramify in a splitting field or divide the discriminant or
the leading coefficient of `f`, Dedekind's theorem
(`TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees`) identifies the
pattern with the full cycle type of an arithmetic Frobenius, so that the statement is
natural-density Chebotarev for a set of automorphisms closed under conjugacy.

The corresponding statement for the residue degrees in an intermediate field of a Galois extension
of number fields is `NumberField.Chebotarev.hasNaturalDensity_setOf_map_inertiaDeg_eq`.

## Main results

* `NumberField.Chebotarev.hasNaturalDensity_setOf_factorDegrees_eq`: the natural density of the
  set of primes of `𝓞 ℚ` at which `f` has a given factorization pattern.
* `NumberField.Chebotarev.tendsto_card_primes_factorDegrees`: the same density as the limit of
  proportions of rational primes `p ≤ N`.

## References

* Compare the prior formalization of `tendsto_card_primes_factorDegrees` in B. Braams,
  [lean-POLY](https://github.com/bjbraams/lean-POLY), `POLY/Galois/Reduction.lean` and
  `POLY/Galois/FrobeniusDensity.lean`. Here integral normalization also covers non-monic inputs.
* M. Pohst, H. Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University Press 1989,
  p. 130.
* V. V. Prasolov, *Polynomials*, Springer 2004, p. 218.
* P. Stevenhagen, H. W. Lenstra, *Chebotarev and his density theorem*, Math. Intelligencer 18
  (1996), §3.
-/

public section

open IsDedekindDomain Filter Topology Polynomial
open scoped NumberField

namespace NumberField.Chebotarev

variable {f : ℤ[X]}

open scoped Classical in
/-- **The Frobenius density theorem.** Let `f` be an integer polynomial that is separable over `ℚ`,
let `E` be an extension of `ℚ` in which `f` splits, and let `lam` be a multiset of natural
numbers. The primes `p` for which `f` modulo `p` is separable with irreducible factors of degrees
`lam` have, as places of `ℚ`, natural density the proportion of the elements of the Galois group of
`f` over `ℚ` that permute the roots of `f` in `E` with full cycle type `lam`. -/
theorem hasNaturalDensity_setOf_factorDegrees_eq (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] (lam : Multiset ℕ) :
    NumberField.Set.HasNaturalDensity
      {v : HeightOneSpectrum (𝓞 ℚ) | ∃ _ : Fact (Ideal.absNorm v.asIdeal).Prime,
        (f.map (Int.castRingHom (ZMod (Ideal.absNorm v.asIdeal)))).Separable ∧
          f.factorDegrees (Ideal.absNorm v.asIdeal) = lam}
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom _ E σ).fullCycleType = lam} : ℝ) /
        Nat.card (f.map (Int.castRingHom ℚ)).Gal) := by
  set g := f.map (Int.castRingHom ℚ)
  have : IsGalois ℚ g.SplittingField := IsGalois.of_separable_splitting_field hsep
  have : Fact ((g.map (algebraMap ℚ g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  set φ := (Gal.galActionHom g g.SplittingField).comp (Gal.restrict g g.SplittingField)
  have hdens := hasNaturalDensity_biUnion_frobeniusPrimeSet_mk ℚ g.SplittingField
    (X := {σ | (φ σ).fullCycleType = lam}) fun σ hσ τ h ↦
      (Equiv.Perm.fullCycleType_eq_of_isConj (φ.map_isConj h)).symm.trans hσ
  have hcard := Gal.natCard_setOf_fullCycleType_restrict_eq g E g.SplittingField lam
  rw [Gal.card_of_separable hsep, ← IsGalois.card_aut_eq_finrank, ← hcard]
  -- The bad primes are the ramified ones and the divisors of the leading coefficient and of the
  -- discriminant.
  have hf : f ≠ 0 := fun h ↦ hsep.ne_zero (by simp [g, h])
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hdisc : f.discr ≠ 0 := by
    simpa using (f.separable_map_iff_map_discr_ne_zero _ (by simpa using hf)).mp hsep
  refine hdens.of_finite_symmDiff (((ramifiedPrimes ℚ g.SplittingField).finite_toSet.union
    (TauCeti.finite_setOf_mem_asIdeal (R := 𝓞 ℚ)
      (Int.cast_ne_zero.mpr (mul_ne_zero hlc hdisc)))).subset fun v hv ↦ ?_)
  by_contra hbad
  rw [Set.mem_union, not_or, Finset.mem_coe, mem_ramifiedPrimes_iff, not_not,
    Set.mem_ofPred_eq, Rat.HeightOneSpectrum.intCast_mem_iff_absNorm_asIdeal_dvd] at hbad
  obtain ⟨hur, hdvd⟩ := hbad
  have hp : Fact (Ideal.absNorm v.asIdeal).Prime :=
    ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v⟩
  have hplc := fun h ↦ hdvd (dvd_mul_of_dvd_left h f.discr)
  have hsepp := (f.separable_map_zmod_iff_not_dvd_discr _ hplc).mpr
    fun h ↦ hdvd (dvd_mul_of_dvd_right h f.leadingCoeff)
  -- Dedekind's theorem at a Frobenius over `v`.
  have key (Q : Ideal (𝓞 g.SplittingField)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
      {σ : g.SplittingField ≃ₐ[ℚ] g.SplittingField} (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
      (φ σ).fullCycleType = f.factorDegrees (Ideal.absNorm v.asIdeal) := by
    have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
    exact TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees hplc
      hsepp.squarefree Q ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mp hσ)
  simp only [Set.mem_symmDiff, Set.mem_iUnion, exists_prop] at hv
  rcases hv with ⟨⟨_, _, h⟩, hnot⟩ | ⟨⟨σ, hσ, hv⟩, hnot⟩
  · obtain ⟨σ, hσ⟩ := ConjClasses.mk_surjective (artinSymbol v.asIdeal hur)
    have hv := hσ ▸ mem_frobeniusPrimeSet_artinSymbol hur
    obtain ⟨⟨Q, _, _⟩, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
    exact hnot ⟨σ, (key Q hQ).trans h, hv⟩
  · obtain ⟨⟨Q, _, _⟩, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
    exact hnot ⟨hp, hsepp, (key Q hQ).symm.trans hσ⟩

open scoped Classical in
/-- **The Frobenius density theorem for rational primes.** Let `f` be an integer polynomial that is
separable over `ℚ`, let `E` be an extension of `ℚ` in which `f` splits (for example `ℂ`), and let
`lam` be a multiset of natural numbers. As `N → ∞`, the proportion of the primes `p ≤ N` for which
`f` modulo `p` is separable with irreducible factors of degrees `lam` tends to the proportion of
the elements of the Galois group of `f` over `ℚ` that permute the roots of `f` in `E` with full
cycle type `lam`. -/
theorem tendsto_card_primes_factorDegrees (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] (lam : Multiset ℕ) :
    Tendsto (fun N : ℕ ↦
        (((Finset.range (N + 1)).filter fun p ↦ ∃ _ : Fact p.Prime,
            (f.map (Int.castRingHom (ZMod p))).Separable ∧ f.factorDegrees p = lam).card : ℝ) /
          ((Finset.range (N + 1)).filter Nat.Prime).card)
      atTop
      (𝓝 ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom _ E σ).fullCycleType = lam} : ℝ) /
        Nat.card (f.map (Int.castRingHom ℚ)).Gal)) :=
  NumberField.Set.tendsto_card_filter_div_of_hasNaturalDensity _ (fun _ h ↦ h.1.out)
    (hasNaturalDensity_setOf_factorDegrees_eq hsep E lam)

end NumberField.Chebotarev
