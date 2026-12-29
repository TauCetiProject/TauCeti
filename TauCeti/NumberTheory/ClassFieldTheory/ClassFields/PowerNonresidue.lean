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

The hypothesis on `e` is checked through ramification, for any abelian extension `L/K` with
admissible modulus `𝔪`, such as the ray class field:

* if a real place of `K` does not divide `𝔪`, it stays real in `L`, so `-1` is not a square in `L`;
* if a prime `v` does not divide `𝔪`, it is unramified in `L`. For `n ≠ 1`, an element
  `e ≡ r ^ n` modulo `v` but not modulo `v²`, where `n r ∈ v`, is therefore not an `n`-th power
  in `L`.

## Main results

* `TauCeti.ClassFieldTheory.infinite_setOf_idealClass_eq_and_forall_pow_sub_notMem`: the theorem on
  primes in a ray class.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.sq_ne_neg_one`: the criterion at a real place.
* `TauCeti.ClassFieldTheory.IsAdmissibleModulus.pow_ne_algebraMap`: the criterion at a prime.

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

namespace IsAdmissibleModulus

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L] {𝔪 : Modulus K}

/-- If a real place of `K` does not divide a modulus admissible for `L/K`, then `-1` is not a square
in `L`: the place stays real in `L`. -/
theorem sq_ne_neg_one (h : IsAdmissibleModulus K L 𝔪)
    {w : {w : InfinitePlace K // w.IsReal}} (hw : w ∉ 𝔪.infinitePart) (x : L) : x ^ 2 ≠ -1 := by
  intro hx
  obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := K) (K := L) w
  have : w'.LiesOver (w : InfinitePlace K) := ⟨congrArg Subtype.val hw'⟩
  have hreal := (h.isUnramified_of_forall_ne (fun v hv hvw ↦ hw ((Subtype.ext hvw : v = w) ▸ hv))
    w').liesOver_isReal_over w' (w : InfinitePlace K) w.property
  have := isTotallyComplex_of_sq_ratCast_of_neg (x := x) (r := -1) (by simp [hx]) (by norm_num)
  exact InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w') hreal

/-- Let `v` be a prime not dividing a modulus admissible for `L/K`, and let `n ≠ 1`. If `e ≡ r ^ n`
modulo `v` but not modulo `v²`, and `n r ∈ v`, then `e` is not an `n`-th power in `L`: the prime `v`
is unramified in `L`. -/
theorem pow_ne_algebraMap (h : IsAdmissibleModulus K L 𝔪) {n : ℕ} (hn : n ≠ 1)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) {e r : 𝓞 K}
    (hr : (n : 𝓞 K) * r ∈ v.asIdeal) (he : e - r ^ n ∈ v.asIdeal)
    (he2 : e - r ^ n ∉ v.asIdeal ^ 2) (x : 𝓞 L) : x ^ n ≠ algebraMap (𝓞 K) (𝓞 L) e := fun hx ↦ by
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  exact NumberField.not_isUnramifiedAt_of_pow_eq_of_sub_pow_notMem_sq hn hx hr he he2 Q
    (h.isUnramifiedAway v hv Q)

end IsAdmissibleModulus

end TauCeti.ClassFieldTheory
