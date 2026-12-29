/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.Chebotarev
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Transfer

/-!
# Prime counting and natural density for Frobenius classes

For a finite Galois extension `L/K` of number fields, the primes of `K` in a conjugacy class
`C`, counted by `NumberField.Chebotarev.frobeniusPrimeCount`, have count asymptotic to
`(#C / #Gal(L/K)) Li(x)`. The weighted Chebotarev theorem gives the corresponding result for
`ψ_C`; removing higher prime powers and Abel summation give the count.
The count for the trivial extension gives the all-prime denominator, and comparison with it
then gives natural density.

## Main results

* `NumberField.Chebotarev.tendsto_frobeniusTheta`: the weighted prime count divided by `x`
  tends to `#C / #Gal(L/K)`.
* `NumberField.Chebotarev.tendsto_frobeniusPrimeCount`: the prime count divided by `x / log x`
  tends to `#C / #Gal(L/K)`.
* `NumberField.Chebotarev.frobeniusPrimeCount_isEquivalent_logIntegral`: the prime count is
  asymptotic to `(#C / #Gal(L/K)) Li(x)`.
* `NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet`: the same ratio is the natural
  density of the Frobenius prime set.
* `NumberField.Chebotarev.hasNaturalDensity_setOf_exists_mem_frobeniusPrimeSet`: for a subset `X`
  of `Gal(L/K)` closed under conjugacy, the primes with Frobenius class in `X` have natural
  density `#X / #Gal(L/K)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
* S. Lang, *Algebraic Number Theory*, Chapter XV, for the passage from `ψ` to prime counting.
-/

public section

open Asymptotics Filter NumberField TauCeti
open scoped NumberField Topology

namespace NumberField.Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- The logarithmically weighted count of a Frobenius class satisfies
`ϑ_C(x) = (#C / #Gal(L/K)) x + o(x)`. -/
private theorem frobeniusTheta_asymptotic (C : ConjClasses (L ≃ₐ[K] L)) :
    (fun x : ℝ ↦ frobeniusTheta K L C x -
      ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) * x) =o[atTop] id := by
  have h := (frobeniusPsi_asymptotic K L C).sub
    (frobeniusPsi_sub_frobeniusTheta_isLittleO C)
  exact h.congr_left fun x ↦ by ring

/-- The Frobenius `ϑ` function divided by `x` tends to `#C / #Gal(L/K)`. -/
theorem tendsto_frobeniusTheta (C : ConjClasses (L ≃ₐ[K] L)) :
    Tendsto (fun x : ℝ ↦ frobeniusTheta K L C x / x) atTop
      (𝓝 ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L))) :=
  (isLittleO_sub_mul_iff_tendsto_div (eventually_ne_atTop 0)).mp
    (frobeniusTheta_asymptotic K L C)

/-- The Frobenius prime count is `(#C / #Gal(L/K)) Li(x) + o(x / log x)`. -/
private theorem frobeniusPrimeCount_sub_mul_logIntegral_isLittleO
    (C : ConjClasses (L ≃ₐ[K] L)) :
    (fun x : ℝ ↦ (frobeniusPrimeCount K L C x : ℝ) -
      ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) * Real.logIntegral x)
      =o[atTop] fun x : ℝ ↦ x / Real.log x := by
  simpa only [natCast_frobeniusPrimeCount] using
    (primeCount_sub_mul_logIntegral_isLittleO (K := K)
      (S := frobeniusPrimeSet K L C)
      (δ := (Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L))
      (by simpa only [← frobeniusTheta_def] using frobeniusTheta_asymptotic K L C))

/-- The Frobenius prime count is asymptotic to `(#C / #Gal(L/K)) Li(x)`. -/
theorem frobeniusPrimeCount_isEquivalent_logIntegral
    (C : ConjClasses (L ≃ₐ[K] L)) :
    (fun x : ℝ ↦ (frobeniusPrimeCount K L C x : ℝ)) ~[atTop]
      (fun x ↦ ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) *
        Real.logIntegral x) :=
  (frobeniusPrimeCount_sub_mul_logIntegral_isLittleO K L C).trans_isBigO
    (Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right
      (C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))

/-- Qualitative prime-counting Chebotarev: the proportion relative to `x / log x` of primes
whose arithmetic Frobenius lies in `C` tends to `#C / #Gal(L/K)`. -/
theorem tendsto_frobeniusPrimeCount (C : ConjClasses (L ≃ₐ[K] L)) :
    Tendsto (fun x : ℝ ↦ (frobeniusPrimeCount K L C x : ℝ) / (x / Real.log x))
      atTop (𝓝 ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L))) :=
  Real.tendsto_div_div_log_of_isLittleO_logIntegral
    (frobeniusPrimeCount_sub_mul_logIntegral_isLittleO K L C)

/-- The trivial-extension counting theorem gives the all-prime denominator
`π_K(x) / (x / log x) → 1`. -/
private theorem _root_.TauCeti.NumberField.Chebotarev.tendsto_primeCount_univ :
    Tendsto (fun x : ℝ ↦ primeCount K Set.univ x / (x / Real.log x)) atTop (𝓝 1) := by
  simpa only [natCast_frobeniusPrimeCount, TauCeti.NumberField.Chebotarev.frobeniusPrimeSet_self,
    ConjClasses.one_eq_mk_one,
    ConjClasses.card_carrier_mk_one, Nat.card_unique, Nat.cast_one, div_one] using
    tendsto_frobeniusPrimeCount K K 1

/-- Natural-density Chebotarev: among the primes of `K`, the primes with arithmetic Frobenius
class `C` have density `#C / #Gal(L/K)`. -/
theorem hasNaturalDensity_frobeniusPrimeSet (C : ConjClasses (L ≃ₐ[K] L)) :
    NumberField.Set.HasNaturalDensity (frobeniusPrimeSet K L C)
      ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L)) := by
  rw [NumberField.Set.hasNaturalDensity_def]
  apply (IsEquivalent.refl.div (isEquivalent_of_tendsto_one
    (TauCeti.NumberField.Chebotarev.tendsto_primeCount_univ K))).tendsto_nhds_iff.mpr
  simpa only [natCast_frobeniusPrimeCount, Pi.div_def] using tendsto_frobeniusPrimeCount K L C

/-- **Natural-density Chebotarev for a set closed under conjugacy.** If `X ⊆ Gal(L/K)` is closed
under conjugacy, the primes of `K` whose arithmetic Frobenius class is the class of an element of
`X` have natural density `#X / #Gal(L/K)`. -/
theorem hasNaturalDensity_setOf_exists_mem_frobeniusPrimeSet {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ σ ∈ X, ∀ τ, IsConj σ τ → τ ∈ X) :
    NumberField.Set.HasNaturalDensity
      {𝔭 | ∃ σ ∈ X, 𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)}
      ((Nat.card X : ℝ) / Nat.card (L ≃ₐ[K] L)) := by
  classical
  have h := NumberField.Set.hasNaturalDensity_biUnion_finset
    (s := Finset.univ.filter fun C : ConjClasses (L ≃ₐ[K] L) ↦ C.carrier ⊆ X)
    (fun C _ ↦ hasNaturalDensity_frobeniusPrimeSet K L C)
    ((pairwise_disjoint_frobeniusPrimeSet K L).set_pairwise _)
  rw [← Finset.sum_div, ← Nat.cast_sum, ConjClasses.sum_card_carrier_eq_card hX] at h
  convert h using 1
  ext 𝔭
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop]
  constructor
  · rintro ⟨σ, hσ, h𝔭⟩
    exact ⟨_, fun τ hτ ↦ hX σ hσ τ (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hτ).symm), h𝔭⟩
  · rintro ⟨C, hC, h𝔭⟩
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨σ, hC ConjClasses.mem_carrier_mk, h𝔭⟩

end NumberField.Chebotarev
