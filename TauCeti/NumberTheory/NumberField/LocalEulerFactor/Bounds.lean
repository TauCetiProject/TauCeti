/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalEulerFactor.Basic
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Bounds for local Euler factors at one

For a rational prime `p`, the local Euler factor of a number field of degree `n` lies
between one and `(p / (p - 1)) ^ n`. Equality in the upper bound characterizes complete
splitting, without a Galois hypothesis. These estimates control the contribution of a
small rational prime in explicit bounds for Dedekind zeta residues.

The product defining `localEulerFactorAtOne` is expressed as a finite product over the
primes above `p`. In the inert case it is a single factor with norm `p ^ n`.

## References

* S. Louboutin, *On the use of explicit bounds on residues of Dedekind zeta functions
  taking into account the behavior of small primes*, J. Théor. Nombres Bordeaux 17
  (2005), pp. 559–573, in particular pp. 560–561.
-/

public section

open IsDedekindDomain Ideal Module
open scoped NumberField

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The local Euler factor at one is at least one, including at nonprime inputs. -/
theorem one_le_localEulerFactorAtOne (p : ℕ) : 1 ≤ localEulerFactorAtOne K p := by
  rw [localEulerFactorAtOne_eq_finprod]
  refine one_le_finprod fun P ↦ one_le_finprod fun _ ↦ ?_
  have hP : 1 < (absNorm P.asIdeal : ℝ) := by exact_mod_cast P.one_lt_absNorm
  exact (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hP))).mpr
    (sub_le_self _ (inv_nonneg.mpr (by positivity)))

variable {p : ℕ} [hp : Fact p.Prime]

/-- For a prime input, the defining `finprod` is the finite product over the primes above it. -/
theorem localEulerFactorAtOne_eq_prod :
    localEulerFactorAtOne K p = ∏ P ∈ heightOneSpectrumPrimesOverFinset K p,
      (1 - (absNorm P.asIdeal : ℝ)⁻¹)⁻¹ := by
  classical
  have hset : {P : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ P.asIdeal} =
      (heightOneSpectrumPrimesOverFinset K p : Set (HeightOneSpectrum (𝓞 K))) := by
    ext P
    exact mem_heightOneSpectrumPrimesOverFinset_iff.symm
  rw [localEulerFactorAtOne_eq_finprod, hset, finprod_mem_coe_finset]

/-- Bounding each factor by `p / (p - 1)` gives an upper bound using the number of
primes above `p`, which can be sharper than the bound using the field degree. -/
theorem localEulerFactorAtOne_le_pow_card :
    localEulerFactorAtOne K p ≤ ((p : ℝ) / (p - 1)) ^
      (heightOneSpectrumPrimesOverFinset K p).card := by
  classical
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [localEulerFactorAtOne_eq_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun P _ ↦ ?_) fun P hP ↦ ?_
  · have hP : 1 < (absNorm P.asIdeal : ℝ) := by exact_mod_cast P.one_lt_absNorm
    exact (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hP))).le
  · have := liesOver_of_mem_heightOneSpectrumPrimesOverFinset hP
    have hnorm : p ≤ absNorm P.asIdeal := by
      rw [← pow_inertiaDeg p P.asIdeal]
      exact Nat.le_self_pow (inertiaDeg_pos P.asIdeal ℤ).ne' _
    have hnorm' : (p : ℝ) ≤ absNorm P.asIdeal := by exact_mod_cast hnorm
    have hP : 0 < 1 - (absNorm P.asIdeal : ℝ)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp1.trans_le hnorm'))
    have heq : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / (p - 1) := by
      field_simp
    rw [← heq]
    exact (inv_le_inv₀ hP (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1))).mpr
      (sub_le_sub_left ((inv_le_inv₀ (by linarith) (by linarith)).mpr hnorm') 1)

/-- A local Euler factor at a rational prime is at most the completely split value. -/
theorem localEulerFactorAtOne_le :
    localEulerFactorAtOne K p ≤ ((p : ℝ) / (p - 1)) ^ finrank ℚ K := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  refine (localEulerFactorAtOne_le_pow_card K).trans
    (pow_le_pow_right₀ ((le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr
      (by linarith)) ?_)
  have hcard := congrArg Finset.card (map_asIdeal_heightOneSpectrumPrimesOverFinset (K := K)
    (p := p))
  rw [Finset.card_map] at hcard
  exact hcard.trans_le card_primesOverFinset_le_finrank

/-- At a completely split prime, every local norm is `p` and there are `[K : ℚ]` factors. -/
theorem localEulerFactorAtOne_eq_of_ncard_primesOver_eq_finrank
    (hsplit : ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K) :
    localEulerFactorAtOne K p = ((p : ℝ) / (p - 1)) ^ finrank ℚ K := by
  classical
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simpa using hp.out.ne_zero
  have hcard : (heightOneSpectrumPrimesOverFinset K p).card = finrank ℚ K := by
    rw [← hsplit, ← coe_primesOverFinset hp0, Set.ncard_coe_finset,
      ← map_asIdeal_heightOneSpectrumPrimesOverFinset, Finset.card_map]
  rw [localEulerFactorAtOne_eq_prod, ← hcard, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  have := liesOver_of_mem_heightOneSpectrumPrimesOverFinset hP
  rw [absNorm_eq_of_ncard_primesOver_eq_finrank P.asIdeal hsplit]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  field_simp

/-- Equality in the local Euler-factor bound holds exactly at completely split primes.
The field need not be Galois. -/
theorem localEulerFactorAtOne_eq_pow_iff :
    localEulerFactorAtOne K p = ((p : ℝ) / (p - 1)) ^ finrank ℚ K ↔
      ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K := by
  classical
  refine ⟨fun h ↦ ?_, localEulerFactorAtOne_eq_of_ncard_primesOver_eq_finrank K⟩
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hb : 1 < (p : ℝ) / (p - 1) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hle := localEulerFactorAtOne_le_pow_card K (p := p)
  rw [h, pow_le_pow_iff_right₀ hb] at hle
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simpa using hp.out.ne_zero
  rw [← coe_primesOverFinset hp0, Set.ncard_coe_finset,
    ← map_asIdeal_heightOneSpectrumPrimesOverFinset, Finset.card_map]
  apply le_antisymm _ hle
  have hcard := congrArg Finset.card (map_asIdeal_heightOneSpectrumPrimesOverFinset (K := K)
    (p := p))
  rw [Finset.card_map] at hcard
  exact hcard.trans_le card_primesOverFinset_le_finrank

/-- The local Euler factor for the rational field is `p / (p - 1)`. -/
@[simp]
theorem localEulerFactorAtOne_rat : localEulerFactorAtOne ℚ p = (p : ℝ) / (p - 1) := by
  simpa using localEulerFactorAtOne_eq_of_ncard_primesOver_eq_finrank ℚ
    (by simpa using _root_.NumberField.ncard_primesOver_ringOfIntegers_rat p)

omit [Fact p.Prime] in
/-- A single unramified height-one prime above `p` gives the inert local factor.
Primality of `p` follows from the singleton hypothesis. -/
theorem localEulerFactorAtOne_eq_of_primesOver_eq_singleton (P : HeightOneSpectrum (𝓞 K))
    (hP : (span {(p : ℤ)}).primesOver (𝓞 K) = {P.asIdeal})
    (he : P.asIdeal.ramificationIdx ℤ = 1) :
    localEulerFactorAtOne K p = (1 - ((p : ℝ) ^ finrank ℚ K)⁻¹)⁻¹ := by
  have hmem : P.asIdeal ∈ (span {(p : ℤ)}).primesOver (𝓞 K) :=
    hP ▸ Set.mem_singleton P.asIdeal
  have := hmem.2
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    have : P.asIdeal.LiesOver (⊥ : Ideal ℤ) := by simpa using hmem.2
    exact P.ne_bot (eq_bot_of_liesOver_bot ℤ P.asIdeal)
  have hprime := isPrime_of_liesOver P.asIdeal (span {(p : ℤ)})
  have : Fact p.Prime := ⟨Nat.prime_iff_prime_int.mpr
    ((span_singleton_prime (by exact_mod_cast hp0)).mp hprime)⟩
  have hset : {Q : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ Q.asIdeal} = {P} := by
    ext Q
    constructor
    · intro hQ
      have hQmem : Q.asIdeal ∈ (span {(p : ℤ)}).primesOver (𝓞 K) :=
        ⟨Q.isPrime, (liesOver_span_natCast_iff Q.isPrime.ne_top).mpr hQ⟩
      exact Set.mem_singleton_iff.mpr (HeightOneSpectrum.ext
        (Set.mem_singleton_iff.mp (hP ▸ hQmem)))
    · intro hQ
      simpa only [Set.mem_singleton_iff.mp hQ, Set.mem_ofPred_eq] using
        (liesOver_span_natCast_iff P.isPrime.ne_top).mp hmem.2
  rw [localEulerFactorAtOne_eq_finprod, hset, finprod_mem_singleton,
    absNorm_eq_pow_finrank_of_primesOver_eq_singleton P.asIdeal hP he, Nat.cast_pow]

/-- The normalized contribution of the rational prime two is at most one. -/
theorem localEulerFactorAtOne_two_div_pow_le_one :
    localEulerFactorAtOne K 2 / 2 ^ finrank ℚ K ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := localEulerFactorAtOne_le K (p := 2)
  norm_num at h
  exact (div_le_one (by positivity : (0 : ℝ) < 2 ^ finrank ℚ K)).mpr h

/-- The normalized contribution at two is one exactly when two splits completely. -/
theorem localEulerFactorAtOne_two_div_pow_eq_one_iff :
    localEulerFactorAtOne K 2 / 2 ^ finrank ℚ K = 1 ↔
      ((span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [div_eq_one_iff_eq (by positivity)]
  have h := localEulerFactorAtOne_eq_pow_iff K (p := 2)
  norm_num at h
  exact h

end TauCeti.NumberField
