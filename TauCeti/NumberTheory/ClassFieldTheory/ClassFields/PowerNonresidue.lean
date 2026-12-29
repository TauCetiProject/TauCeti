/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.Chebotarev.Density.PowerNonresidue
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting

/-!
# Primes in a ray class modulo which an element is not an `n`-th power

Let `K` be a number field containing the `n`-th roots of unity, `𝔪` a modulus of `K`, and `e ∈ 𝓞 K`
an element that is not an `n`-th power in the ray class field of `𝔪`. Then every ray class modulo
`𝔪` contains infinitely many primes modulo which `e` is not an `n`-th power. This is Chebotarev's
theorem in the field obtained from the ray class field by adjoining an `n`-th root of `e`.

The hypothesis on `e` can be checked through ramification, by
`TauCeti.ClassFieldTheory.IsAdmissibleModulus.sq_ne_neg_one` at a real place and
`TauCeti.ClassFieldTheory.IsAdmissibleModulus.pow_ne_algebraMap` at a prime.

## Main results

* `TauCeti.ClassFieldTheory.infinite_setOf_idealClass_eq_and_forall_pow_sub_notMem`: the theorem on
  primes in a ray class.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, the proof of
  Theorem 3.5.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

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

end TauCeti.ClassFieldTheory
