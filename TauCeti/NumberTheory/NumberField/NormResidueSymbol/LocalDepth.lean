/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalDepthOrder.Basic
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.DeepUnits
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation
import TauCeti.RingTheory.RamificationInertia.Basic

/-!
# Norm-residue symbols at the depth of a level

Let `K` be a number field containing the `n`-th roots of unity and let `I` be an ideal of `𝓞 K`
whose local-depth order `r(I)` is divisible by `n`. Then for `b ∈ I` nonzero and any finite place
`v`, the norm-residue symbol `(a, b)_v` of degree `n` depends only on the residue class modulo `b`
of the `v`-adic unit `a ∈ Kˣ`. This includes the places above `n`, where the symbol is wild: the
condition `n ∣ r(I)` says exactly that `b` is deep enough at those places for the local theorem
`TauCeti.normResidueSymbol_eq_of_valuation_sub_le` to apply.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.normResidueSymbolAtFinitePlace_eq_of_valuation_sub_le`: the
  symbol `(a, b)_v` depends only on `a` modulo `b`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), §3 and the Appendix.
-/

public section

open scoped WithZero

open Ideal UniqueFactorizationMonoid IsDedekindDomain NumberField NumberField.Units TauCeti
  TauCeti.NumberField
open scoped ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {I : Ideal (𝓞 K)}
  (v : HeightOneSpectrum (𝓞 K))

/-- A level whose local-depth order is divisible by `n` splits at every finite place as
`v(I) = i + v(n)`, where `i` is a depth satisfying `v(q) ≤ (q - 1) i` for all primes `q ∣ n`. -/
private theorem exists_depth_of_dvd_localDepthOrder (hn : n ∣ localDepthOrder K I)
    (hnv : (n : v.adicCompletion K) ≠ 0) :
    ∃ i : ℕ, i + natCastValuation (v.adicCompletion K) n hnv =
        (normalizedFactors I).count v.asIdeal ∧
      ∀ q : ℕ, q.Prime → ∀ hqv : (q : v.adicCompletion K) ≠ 0, q ∣ n →
        natCastValuation (v.adicCompletion K) q hqv ≤ (q - 1) * i := by
  set p := ringChar 𝓀[v.adicCompletion K]
  by_cases hp : p ∣ n
  swap
  · -- all the valuations vanish
    refine ⟨_, by rw [(natCastValuation_eq_zero_iff_not_dvd _ n hnv).2 hp, add_zero],
      fun q _ hqv hq ↦ ?_⟩
    rw [(natCastValuation_eq_zero_iff_not_dvd _ q hqv).2 fun h ↦ hp (h.trans hq)]
    exact Nat.zero_le _
  have hp' : p.Prime := CharP.char_is_prime 𝓀[v.adicCompletion K] _
  have : Fact p.Prime := ⟨hp'⟩
  have hpv : (p : v.adicCompletion K) ≠ 0 := fun h ↦ hnv <| by
    obtain ⟨m, hm⟩ := hp
    rw [hm, Nat.cast_mul, h, zero_mul]
  have hmem : (p : 𝓞 K) ∈ v.asIdeal := v.ringChar_residueField_adicCompletion_dvd_iff.1 dvd_rfl
  have : v.asIdeal.LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_natCast_iff v.isPrime.ne_top).2 hmem
  -- `v(p) = e` and `v(n) = k e` with `k = ord_p n`, and `k ≤ j(I, p)`
  have he : natCastValuation (v.adicCompletion K) p hpv = v.asIdeal.ramificationIdx ℤ := by
    rw [natCastValuation_completion_eq_multiplicity_span,
      ramificationIdx_eq_count_normalizedFactors_span_natCast v.asIdeal
        (Nat.cast_ne_zero.2 hp'.ne_zero), Ideal.count_normalizedFactors_eq_multiplicity]
  have hkn : padicValNat p n = n.factorization p := by
    rw [Nat.factorization_def n hp', Nat.padicValNat_def]
  have hk0 : padicValNat p n ≠ 0 :=
    hkn ▸ (hp'.factorization_pos_of_dvd (NeZero.ne n) hp).ne'
  have hk : padicValNat p n ≤ localDepthExponent K I p := by
    rw [← factorization_localDepthOrder, hkn]
    exact (Nat.factorization_le_iff_dvd (NeZero.ne n) (localDepthOrder_pos I).ne').2 hn p
  have hle := ((le_localDepthExponent_iff_ramificationIdx_mul_le hk0).1 hk).2 v.asIdeal
    ⟨v.isPrime, inferInstance⟩
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp'.one_lt
  have hle' : natCastValuation (v.adicCompletion K) n hnv ≤
      (normalizedFactors I).count v.asIdeal := by
    rw [natCastValuation_eq_padicValNat_mul _ hnv hpv, he]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ hle) hp1
    nlinarith
  refine ⟨_, Nat.sub_add_cancel hle', fun q hq hqv hqn ↦ ?_⟩
  by_cases hpq : p ∣ q
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' hq).1 hpq
    rw [natCastValuation_eq_padicValNat_mul _ hnv hpv, he, Nat.mul_sub]
    refine Nat.le_sub_of_add_le (le_trans (le_of_eq ?_) hle)
    ring
  · rw [(natCastValuation_eq_zero_iff_not_dvd _ q hqv).2 hpq]
    exact Nat.zero_le _

variable [HasEnoughRootsOfUnity K n]

/-- **The symbol at the depth of a level.** Suppose that `n` divides the local-depth order of `I`,
and let `b ∈ I` be nonzero. At every finite place `v`, the norm-residue symbol `(a, b)_v` of degree
`n` takes the same value at any two `v`-adic units `a, a' ∈ Kˣ` that are congruent modulo `b` at
`v`. -/
theorem normResidueSymbolAtFinitePlace_eq_of_valuation_sub_le (hn : n ∣ localDepthOrder K I)
    {a a' b : Kˣ} {β : 𝓞 K} (hβ : β ∈ I) (hb : algebraMap (𝓞 K) K β = b)
    (ha : v.valuation K (a : K) = 1) (ha' : v.valuation K (a' : K) = 1)
    (hab : v.valuation K ((a : K) - a') ≤ v.valuation K (b : K)) :
    v.normResidueSymbolAtFinitePlace n a b = v.normResidueSymbolAtFinitePlace n a' b := by
  have hnv : (n : v.adicCompletion K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (v.adicCompletion K)), map_ne_zero]
    exact Nat.cast_ne_zero.2 (NeZero.ne n)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact b.ne_zero (by rw [← hb, map_zero])
  obtain ⟨i, hi, hq⟩ := v.exists_depth_of_dvd_localDepthOrder hn hnv
  apply restrictRootsOfUnity_injective (algebraMap K (v.adicCompletion K)) n
    (algebraMap K (v.adicCompletion K)).injective
  rw [restrictRootsOfUnity_normResidueSymbolAtFinitePlace,
    restrictRootsOfUnity_normResidueSymbolAtFinitePlace]
  refine normResidueSymbol_eq_of_valuation_sub_le hnv hq
    ((v.unitsMap_algebraMap_mem_unitFiltration_zero_iff a).2 ha)
    ((v.unitsMap_algebraMap_mem_unitFiltration_zero_iff a').2 ha') ?_ ?_
  · refine le_of_le_of_eq ?_ (v.toAdd_normalizedValuation_unitsMap_algebraMap b).symm
    rw [hi, ← hb, v.ord_valuation_algebraMap_eq_multiplicity hβ0, Nat.cast_le,
      ← Ideal.count_normalizedFactors_eq_multiplicity]
    refine Multiset.count_le_of_le _ ((dvd_iff_normalizedFactors_le_normalizedFactors ?_ ?_).1 ?_)
    · rintro rfl
      exact hβ0 (mem_bot.1 hβ)
    · simpa using hβ0
    · rwa [dvd_span_singleton]
  · refine (ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).le_iff_le.2 ?_
    simpa [← map_sub, valuedAdicCompletion_algebraMap] using hab

end IsDedekindDomain.HeightOneSpectrum
