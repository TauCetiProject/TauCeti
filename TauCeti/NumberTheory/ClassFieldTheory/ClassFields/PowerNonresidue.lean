/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.Chebotarev.Density.PowerNonresidue
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.DeepUnits
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation

/-!
# Primes in a ray class modulo which an element is not an `n`-th power

Let `K` be a number field containing the `n`-th roots of unity, `𝔪` a modulus of `K`, and `e ∈ 𝓞 K`
an element that is not an `n`-th power in the ray class field of `𝔪`. Then every ray class modulo
`𝔪` contains infinitely many primes modulo which `e` is not an `n`-th power. This is Chebotarev's
theorem in the field obtained from the ray class field by adjoining an `n`-th root of `e`.

The hypothesis on `e` can be checked through ramification, by
`TauCeti.ClassFieldTheory.IsAdmissibleModulus.sq_ne_neg_one` at a real place and
`TauCeti.ClassFieldTheory.IsAdmissibleModulus.pow_ne_algebraMap` at a prime. At a prime `v` it can
also be checked with the norm-residue symbol: if `e` is an `n`-th power in the ray class field,
every unit of `K_v` whose depth is at least the exponent of `v` in `𝔪` pairs trivially with `e`
(`TauCeti.ClassFieldTheory.IsAdmissibleModulus.normResidueSymbol_eq_one`). If `n` is a power of the
prime number below `v` and the exponent of `v` in `𝔪` is small, the local symbol is not trivial on
units of that depth, so some residue class modulo a power of `v` consists of suitable elements `e`.

## Main results

* `TauCeti.ClassFieldTheory.infinite_setOf_idealClass_eq_and_forall_pow_sub_notMem`: the theorem on
  primes in a ray class.
* `TauCeti.ClassFieldTheory.exists_forall_pow_ne_algebraMap`: a residue class of elements that are
  not `ℓ ^ (j + 1)`-th powers in any ray class field of small exponent at a prime above `ℓ`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, the proof of
  Theorem 3.5.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

/-- **Primes in a ray class modulo which `e` is not an `n`-th power.** Let `K` contain the `n`-th
roots of unity, and let `e ∈ 𝓞 K` not be an `n`-th power in the ray class field of the
modulus `𝔪`. Every ray class modulo `𝔪` contains infinitely many primes modulo which `e` is not an
`n`-th power. -/
theorem infinite_setOf_idealClass_eq_and_forall_pow_sub_notMem {K : Type} [Field K] [NumberField K]
    {n : ℕ} [HasEnoughRootsOfUnity (𝓞 K) n] (𝔪 : Modulus K) {e : 𝓞 K}
    (he : ∀ x : 𝓞 (rayClassField 𝔪), x ^ n ≠ algebraMap (𝓞 K) _ e) (g : RayClassGroup 𝔪) :
    {v : HeightOneSpectrum (𝓞 K) |
      (∃ hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪, idealClass 𝔪 ⟨v.asIdeal, hv⟩ = g) ∧
        ∀ x : 𝓞 K, x ^ n - e ∉ v.asIdeal}.Infinite := by
  refine ((Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_forall_pow_sub_notMem he
    (rayClassArtinEquiv 𝔪 g)).sdiff 𝔪.support.finite_toSet).mono ?_
  rintro v ⟨⟨hv, hve⟩, hv𝔪⟩
  have hv' : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
    NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hv𝔪)
  exact ⟨⟨hv', (rayClassArtinEquiv 𝔪).injective
    ((mem_frobeniusPrimeSet_rayClassField_iff hv').mp hv)⟩, hve⟩

/-- **Elements that are not prime-power powers in ray class fields of bounded exponent.** Let `ℓ` be
a prime number, let `K` contain the `ℓ ^ (j + 1)`-th roots of unity, and let `v` be a prime above
`ℓ` with ramification index `e(v)` over `ℤ`. If `(ℓ - 1) h < e(v) ((j + 1) (ℓ - 1) + 1)`, there is a
residue class modulo a power of `v`, consisting of elements of `𝓞 K` outside `v`, none of which is
an `ℓ ^ (j + 1)`-th power in the ray class field of a modulus whose exponent at `v` is at most `h`.
-/
theorem exists_forall_pow_ne_algebraMap {K : Type} [Field K] [NumberField K] {ℓ j h : ℕ}
    (hℓ : ℓ.Prime) [HasEnoughRootsOfUnity K (ℓ ^ (j + 1))] {v : HeightOneSpectrum (𝓞 K)}
    (hv : (ℓ : 𝓞 K) ∈ v.asIdeal)
    (hh : (ℓ - 1) * h < v.asIdeal.ramificationIdx ℤ * ((j + 1) * (ℓ - 1) + 1)) :
    ∃ (r : 𝓞 K) (N : ℕ), r ∉ v.asIdeal ∧ ∀ e : 𝓞 K, e - r ∈ v.asIdeal ^ N →
      ∀ 𝔪 : Modulus K, 𝔪.exponent v ≤ h → ∀ x : 𝓞 (rayClassField 𝔪),
        x ^ ℓ ^ (j + 1) ≠ algebraMap (𝓞 K) _ e := by
  have : NeZero (ℓ ^ (j + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have := (algebraMap K (v.adicCompletion K)).charZero
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have := (TauCeti.NumberField.liesOver_span_natCast_iff v.isPrime.ne_top).2 hv
  have hℓK : (ℓ : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have hnK : ((ℓ ^ (j + 1) : ℕ) : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  rw [← v.natCastValuation_completion_eq_ramificationIdx ℓ hℓK] at hh
  obtain ⟨a, ha, u, hu, hau⟩ := exists_normResidueSymbol_ne_one_of_prime_pow hℓ hℓK hh
  -- All units close to `a` differ from `a` by an `ℓ ^ (j + 1)`-th power.
  have hN := unitFiltration_le_range_powMonoidHom hnK fun p hp hpK hpn ↦
    natCastValuation_lt_sub_one_mul_of_lt_of_dvd hnK (Nat.lt_succ_self _) hp hpK hpn
  rw [← powerSubgroup_eq_range_powMonoidHom] at hN
  set N := (natCastValuation (v.adicCompletion K) (ℓ ^ (j + 1)) hnK).succ +
    natCastValuation (v.adicCompletion K) (ℓ ^ (j + 1)) hnK
  obtain ⟨r, hr, hrN⟩ :=
    v.exists_forall_div_unitsMap_algebraMap_mem_unitFiltration ha (n := N) (by lia)
  refine ⟨r, N, hr, fun e he 𝔪 h𝔪 x hx ↦ hau ?_⟩
  have he0 : algebraMap (𝓞 K) K e ≠ 0 := by
    rw [map_ne_zero_iff _ RingOfIntegers.coe_injective]
    rintro rfl
    exact hr (by simpa using Ideal.pow_le_self (by lia) he)
  have hE := (isAdmissibleModulus_rayClassField 𝔪).normResidueSymbol_eq_one
    (unitFiltration_antitone h𝔪 hu) (e := Units.mk0 _ he0) (x := (x : rayClassField 𝔪))
    (by rw [Units.val_mk0, ← map_pow, hx, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply])
  rw [normResidueSymbol_eq_one_comm, ← div_mul_cancel a
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) (Units.mk0 _ he0)),
    normResidueSymbol_mul_right, hE, mul_one]
  exact normResidueSymbol_eq_one_of_mem_powerSubgroup_right u (hN (hrN e _ rfl he))

end TauCeti.ClassFieldTheory
