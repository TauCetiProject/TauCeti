/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizationBudget

/-!
# The divisibility budget for composite theta lifts

A single integral source submodule at each prime-adic embedding must enforce the coefficient
bounds for all allowed twists and chain data. At ordinary primes the full integral source works;
at exceptional primes and at the level prime one uses the submodules supplied by the Hecke and
level operators, respectively. Restricting to the ramified source does not increase the
colength, and the same numerical loss pays for both the local bounds and their log-weighted sum.

## Main results

* `TauCeti.OneSidedBound.compositeLift_divisibility_budget`: one submodule of the ramified
  integral source per prime-adic embedding, of colength at most `p ^ (allowedLoss · D)`, on which
  every coefficient test of the allowed lifts has norm at most `p ^ (allowedLoss − gain)`; the
  log-weighted sums of `allowedLoss` fit the global budget.

## Provenance

* The four-prime-case comparison is that of `New.Data.exists_colengthDvd_gaugeLe_compositeLift`
  and `New.Data.exists_err_gaugeLe_compositeLift` in
  `New/UpperBound/Divisibility/LocalDivisibility.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #48979](https://github.com/TauCetiProject/TauCeti/pull/48979).
-/

public section

namespace TauCeti.OneSidedBound

/-- Combine the local coefficient estimates for a composite lift on its ramified source.
`M` is the integral source at each embedding and `R` is the ramified complex subspace.
The index `J ι` enumerates the coefficient tests of all allowed lifts at `ι`. One common
submodule suffices for these tests. Its colength exponent is bounded in terms of `D`, the
numerical scale of the assumed colength bounds (applications take the dimension of the full
source), and the losses are precisely `allowedLoss`, whose finite log-weighted
sums fit the global budget. When the level prime is small and nonsplit, the small-prime
case takes precedence, as in the definition of `allowedLoss`. -/
theorem compositeLift_divisibility_budget {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {J : PrimePadicIso → Type*} (coeff : (ι : PrimePadicIso) → J ι → V → ℂ)
    (M : (ι : PrimePadicIso) → Submodule ι.integers V) (R : Submodule ℂ V)
    (d : ℕ) [Fact d.Prime] (N : Nat.Primes) {X m f x b D : ℕ} (gain : Nat.Primes → ℝ)
    (exceptional : Set Nat.Primes)
    (hgain : ∀ p ∉ smallNonsplitPrimes d X, gain p ≤ 0)
    (hb : 64 ≤ Real.log b) (hscale : Real.log X ^ 6 ≤ Real.log b) (hm : m ^ 2 ≤ 4 * x)
    (hN : Real.log N.val ≤ 30 * m * Real.log b)
    (hintegral : ∀ ι : PrimePadicIso, ι.primeIndex ≠ N →
      ι.primeIndex ∉ smallNonsplitPrimes d X → ∀ v ∈ M ι, v ∈ R →
        ∀ j, ‖ι.iso (coeff ι j v)‖ ≤ 1)
    (hregular : ∀ ι : PrimePadicIso, ι.primeIndex ∈ smallNonsplitPrimes d X →
      ι.primeIndex ∉ exceptional → ∀ v ∈ M ι, v ∈ R →
        ∀ j, ‖ι.iso (coeff ι j v)‖ ≤ (ι.prime : ℝ) ^
          (2 * primeLoss m f (x * b) b ι.prime - gain ι.primeIndex))
    (hexceptional : ∀ ι : PrimePadicIso, ι.primeIndex ∈ smallNonsplitPrimes d X →
      ι.primeIndex ∈ exceptional → ∃ (S : Submodule ι.integers V) (l : ℕ),
        (l : ℝ) ≤ primeLoss m f (x * b) b ι.prime * D ∧
        (M ι).ColengthDvd S ((ι.prime : ι.integers) ^ l) ∧
        ∀ v ∈ S, v ∈ R → ∀ j, ‖ι.iso (coeff ι j v)‖ ≤ (ι.prime : ℝ) ^
          (2 * primeLoss m f (x * b) b ι.prime - gain ι.primeIndex))
    (hatLevel : ∀ ι : PrimePadicIso, ι.primeIndex = N → ι.primeIndex ∉ smallNonsplitPrimes d X →
      ∃ (S : Submodule ι.integers V) (l : ℕ), (l : ℝ) ≤ (m : ℝ) * f * b * D ∧
        (M ι).ColengthDvd S ((ι.prime : ι.integers) ^ l) ∧
        ∀ v ∈ S, v ∈ R → ∀ j, ‖ι.iso (coeff ι j v)‖ ≤ (ι.prime : ℝ) ^ (2 * (m : ℝ) * f * b)) :
    let err := allowedLoss d X m N.val f (x * b) b
    (∀ U : Finset ℕ, ∑ p ∈ U, err p * Real.log p ≤ (f : ℝ) * (x * b : ℕ) * Real.log b ^ 3) ∧
    ∀ ι : PrimePadicIso, ∃ (S : Submodule ι.integers V) (l : ℕ),
      S ≤ M ι ⊓ R.restrictScalars ι.integers ∧ (l : ℝ) ≤ err ι.prime * D ∧
      (M ι ⊓ R.restrictScalars ι.integers).ColengthDvd S ((ι.prime : ι.integers) ^ l) ∧
      ∀ v ∈ S, ∀ j, ‖ι.iso (coeff ι j v)‖ ≤ (ι.prime : ℝ) ^ (err ι.prime - gain ι.primeIndex) := by
  intro err
  refine ⟨fun U ↦ sum_allowedLoss_mul_log_le d U hb hscale hm hN, fun ι ↦ ?_⟩
  let A := M ι ⊓ R.restrictScalars ι.integers
  let bound := (ι.prime : ℝ) ^ (err ι.prime - gain ι.primeIndex)
  suffices h : ∃ (S : Submodule ι.integers V) (l : ℕ), (l : ℝ) ≤ err ι.prime * D ∧
      (M ι).ColengthDvd S ((ι.prime : ι.integers) ^ l) ∧
      ∀ v ∈ S, v ∈ R → ∀ j, ‖ι.iso (coeff ι j v)‖ ≤ bound by
    obtain ⟨S, l, hl, hc, hv⟩ := h
    have hcol : A.ColengthDvd (A ⊓ S) ((ι.prime : ι.integers) ^ l) :=
      hc.comap LinearMap.id (by simpa only [Submodule.map_id] using (inf_le_left : A ≤ M ι))
        (by rw [Submodule.comap_id, inf_comm])
    exact ⟨A ⊓ S, l, inf_le_left, hl, hcol, fun v hmem ↦ hv v hmem.2 hmem.1.2⟩
  have hdouble (r : ℝ) (hr : 0 ≤ r) : r * D ≤ (2 * r) * D :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg D)
  have hzero : 0 ≤ err ι.prime * D :=
    mul_nonneg (allowedLoss_nonneg d X m N.val f (x * b) b ι.prime) (Nat.cast_nonneg D)
  by_cases hs : ι.primeIndex ∈ smallNonsplitPrimes d X
  · have hs' := mem_smallNonsplitPrimes.mp hs
    simp only [PrimePadicIso.coe_primeIndex] at hs'
    have herr := allowedLoss_of_prime_of_lt_of_legendreSym_ne_one d m N.val f (x * b) b
      ι.fact_prime.out hs'.1 hs'.2
    by_cases he : ι.primeIndex ∈ exceptional
    · obtain ⟨S, l, hl, hc, hv⟩ := hexceptional ι hs he
      refine ⟨S, l, hl.trans ?_, hc, by simpa only [bound, err, herr] using hv⟩
      simpa only [err, herr] using hdouble _ (primeLoss_nonneg m f (x * b) b ι.prime)
    · exact ⟨M ι, 0, by simpa using hzero, by simp,
        by simpa only [bound, err, herr] using hregular ι hs he⟩
  · have hp : (1 : ℝ) ≤ ι.prime := by exact_mod_cast ι.fact_prime.out.one_le
    have hg : (ι.prime : ℝ) ^ err ι.prime ≤ bound :=
      Real.rpow_le_rpow_of_exponent_le hp (by linarith only [hgain ι.primeIndex hs])
    have hnot : legendreSym d ι.prime = 1 ∨ X ≤ ι.prime := by
      simpa only [mem_smallNonsplitPrimes, PrimePadicIso.coe_primeIndex,
        not_and_or, not_lt, not_not, or_comm] using hs
    by_cases he : ι.primeIndex = N
    · have hprime : ι.prime = N.val := by
        simpa only [PrimePadicIso.coe_primeIndex] using congrArg Subtype.val he
      have herr : err ι.prime = 2 * (m : ℝ) * f * b := by
        rw [hprime]
        exact allowedLoss_levelPrime d m f (x * b) b N.property (hprime ▸ hnot)
      obtain ⟨S, l, hl, hc, hv⟩ := hatLevel ι he hs
      refine ⟨S, l, hl.trans ?_, hc, fun v hvS hvR j ↦ (hv v hvS hvR j).trans ?_⟩
      · simpa only [herr, mul_assoc] using hdouble ((m : ℝ) * f * b) (by positivity)
      · simpa only [herr] using hg
    · have hne : ι.prime ≠ N.val := fun h ↦ he (Subtype.ext (by simpa only
        [PrimePadicIso.coe_primeIndex] using h))
      have herr : err ι.prime = 0 := allowedLoss_eq_zero d m f (x * b) b hne hnot
      have hone : (1 : ℝ) ≤ bound := by
        simpa only [herr, Real.rpow_zero] using hg
      exact ⟨M ι, 0, by simpa using hzero, by simp,
        fun v hv hvR j ↦ (hintegral ι he hs v hv hvR j).trans hone⟩

end TauCeti.OneSidedBound
