/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Mennicke
public import TauCeti.RingTheory.MennickeSymbol.RelativeK1.FiniteRank
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerNonresidue
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimesInProgressions
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Exponent
import TauCeti.NumberTheory.NumberField.MennickeSymbol.PowerReduction
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder
import TauCeti.RingTheory.MennickeSymbol.PowerReduction

/-!
# The universal Mennicke group of a totally imaginary ring of integers

Let `K` be a totally imaginary number field and `I` an ideal of `𝓞 K`, with local-depth order `r(I)`
(`TauCeti.NumberField.localDepthOrder`). The power residue symbol `(b / a)_{r(I)}` is a surjective
Mennicke symbol at level `I ≠ 0`. This file proves the theorem of Bass, Milnor and Serre that it is
the universal one: it gives an isomorphism of the universal Mennicke group `C_I` with the group of
`r(I)`-th roots of unity of `𝓞 K`. For `J ≤ I` the transition `C_J →* C_I` becomes the power map
`z ↦ z ^ (r(J) / r(I))`.

The group `C_I` is also `SK₁(𝓞 K, I)` and, for `n ≥ 3`, the quotient `SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)`. So
these groups are cyclic of order `r(I)`, and every matrix of `SLₙ(𝓞 K)` congruent to the identity
modulo `I` is relatively elementary if and only if `r(I) = 1`.

## The proof of injectivity

Let `x ∈ C_I` have trivial symbol. The group `C_I` is killed by the number `m` of roots of unity in
`K` (`NumberField.orderOf_mennickeGroup_dvd_torsionOrder`), so it is enough to show that `x` is an
`ℓ ^ n`-th power for every prime number `ℓ`, where `ℓ ^ n` is the largest power of `ℓ` dividing `m`.
Let `ℓ ^ j` be the largest power of `ℓ` dividing `r(I)`. Write `x = [b/a]` with a pair `(a, b)` of a
principal level `(q)`, where `q ∈ I`. The symbol depends only on `a` modulo `b`. So we may assume
that `a` generates a prime of `𝓞 K`. Since `(b / a)_{ℓ ^ j} = 1` and `(q / a)_{ℓ ^ j} = 1`, the
quotient `b / q` is an `ℓ ^ j`-th power modulo `a`.

* If `j = n`, then `x` is an `ℓ ^ n`-th power
  (`Ideal.IsMennickeSymbol.exists_eq_pow_of_dvd_snd_sub_pow_mul`).
* If `j < n`, the definition of `r(I)` gives a prime `v` above `ℓ` at which the level is too shallow
  for degree `ℓ ^ (j + 1)`. We may assume that `b` has the same multiplicity at `v` as `I`. By the
  sharpness of the critical depth of the norm-residue symbol there is `e ∈ 𝓞 K`, prime to `b`, that
  is not an `ℓ ^ (j + 1)`-th power in the ray class field of the modulus `b e ^ (ℓ ^ n)`
  (`TauCeti.ClassFieldTheory.exists_forall_pow_ne_algebraMap`). The power reduction
  `NumberField.exists_mennickeGroupOf_eq_pow_of_forall_pow_ne` shows that `x` is an `ℓ ^ n`-th
  power.

## Main definitions

* `Ideal.MennickeGroup.powerResidueSymbol`: the homomorphism `C_I →* μ_n(𝓞 K)`, `[b/a] ↦ (b / a)_n`,
  for `n ∣ r(I)`.
* `Ideal.MennickeGroup.rootsOfUnityEquiv`: the isomorphism `C_I ≃* μ_{r(I)}(𝓞 K)`.
* `TauCeti.specialIdealAlgebraicK1.rootsOfUnityEquiv`,
  `TauCeti.unstableSpecialIdealAlgebraicK1.rootsOfUnityEquiv`: the isomorphisms of `SK₁(𝓞 K, I)` and
  of `SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)`, `n ≥ 3`, with `μ_{r(I)}(𝓞 K)`.

## Main results

* `Ideal.MennickeGroup.of_eq_of_iff_powerResidueSymbol_eq`: two symbols in `C_I` agree if and
  only if their power residue symbols of degree `r(I)` agree.
* `Ideal.MennickeGroup.natCard_eq_localDepthOrder`: `C_I` has `r(I)` elements. It is cyclic.
* `Ideal.MennickeGroup.rootsOfUnityPowOfDvd_rootsOfUnityEquiv`: the transition `C_J →* C_I` is the
  power map of exponent `r(J) / r(I)`.
* `TauCeti.specialIdealAlgebraicK1.rootsOfUnityPowOfDvd_rootsOfUnityEquiv`,
  `TauCeti.unstableSpecialIdealAlgebraicK1.rootsOfUnityPowOfDvd_rootsOfUnityEquiv`: the same for
  `SK₁(𝓞 K, J) →* SK₁(𝓞 K, I)` and for `SLₙ(𝓞 K, J) ⧸ Eₙ(𝓞 K, J) →* SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)`.
* `Ideal.MennickeGroup.ofLE_bijective_iff_localDepthOrder_eq`: it is bijective if and only if
  `r(J) = r(I)`.
* `TauCeti.comap_toGL_relativeElementarySubgroupGL_eq_ker_map_quotientMk_iff_localDepthOrder_eq_one`
  says that for `n ≥ 3` every matrix of `SLₙ(𝓞 K)` congruent to the identity modulo `I` lies in
  `Eₙ(𝓞 K, I)` if and only if `r(I) = 1`.

## Implementation notes

The reciprocity law behind the power residue symbol and the ray class fields of Tau Ceti are
available for number fields in `Type`, so the results are stated for such fields.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, Theorem 3.6 and its
  proof, and Corollary 4.3.
-/

public section

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.Units TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields TauCeti.NumberField

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

namespace Ideal.MennickeGroup

section PowerReduction

variable {q : 𝓞 K} {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- Let `n ∣ r(q)` and let `(a, b)` be a pair of level `(q)` such that `a` generates a prime of
`𝓞 K`. If `(b / a)_n = 1`, then `b` is an `n`-th power times `q` modulo `a`, because
`(q / a)_n = 1`. -/
private theorem exists_dvd_snd_sub_pow_mul (hn : n ∣ localDepthOrder K (span {q}))
    {p : MennickePair (span {q})} (hp : p.powerResidueSymbol n = 1)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = span {p.fst}) :
    ∃ x : 𝓞 K, p.fst ∣ p.snd - x ^ n * q := by
  obtain ⟨b, hb⟩ := mem_span_singleton.1 p.snd_mem
  have hqa := mem_span_singleton.1 p.fst_sub_one_mem
  have hcop : IsCoprime p.fst b := (hb ▸ p.isCoprime).of_mul_right_right
  let r : MennickePair (span {q}) := ⟨p.fst, q, p.fst_sub_one_mem, mem_span_singleton_self q,
    (hb ▸ p.isCoprime).of_mul_right_left⟩
  have hr : r.powerResidueSymbol n = 1 :=
    (isMennickeSymbol_powerResidueSymbol hn).map_eq_one_of_dvd_fst_sub isUnit_one hqa
  have : (span {p.fst}).IsMaximal := hv ▸ v.isMaximal
  have hN := p.coprime_absNorm_span_fst hn
  have hval {s : MennickePair (span {q})} (hs : s.powerResidueSymbol n = 1) :
      powerResidueSymbolIdeal (span {s.fst}) n (Ideal.Quotient.mk _ s.snd) = 1 := by
    rw [← MennickePair.coe_powerResidueSymbol, hs]; simp
  have h1 := hval hp
  have h2 : powerResidueSymbolIdeal (span {p.fst}) n (Ideal.Quotient.mk _ q) = 1 := hval hr
  rw [hb, map_mul, map_mul, h2, one_mul, powerResidueSymbolIdeal_of_isMaximal,
    powerResidueSymbol_eq_one_iff hN] at h1
  · obtain ⟨y, hy⟩ := h1
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, Ideal.Quotient.eq, mem_span_singleton] at hy
    refine ⟨x, ?_⟩
    rw [hb, ← dvd_neg]
    convert hy.mul_left q using 1
    ring
  · rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    intro h
    exact this.ne_top (span_singleton_eq_top.2 (hcop.isUnit_of_dvd' dvd_rfl h))

/-- If `n ∣ r(q)`, a symbol `[b/a]` of level `(q)` with `(b / a)_n = 1` is an `n`-th power. -/
private theorem exists_mennickeGroupOf_eq_pow_of_dvd (hn : n ∣ localDepthOrder K (span {q}))
    (p : MennickePair (span {q})) (hp : p.powerResidueSymbol n = 1) :
    ∃ p' : MennickePair (span {q}), MennickeGroup.of p = MennickeGroup.of p' ^ n := by
  have hs := MennickeGroup.isMennickeSymbol_of (I := span {q})
  by_cases hb : p.snd = 0
  · exact ⟨.one, by rw [hs.map_eq_one_of_snd_eq_zero hb, hs.map_one, one_pow]⟩
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := .self bot_le
  obtain ⟨t, c, v, -, hc, hv, -⟩ := exists_shiftFst_fst_eq (⊥ : Submonoid (𝓞 K)) p hb
    (mem_span_singleton.1 p.snd_mem) (mem_span_singleton.1 p.fst_sub_one_mem) one_ne_zero
    isCoprime_one_right (T := Set.univ) fun 𝔪 _ _ g ↦ by
      obtain ⟨v, hv⟩ := (infinite_setOf_idealClass_eq 𝔪 g).nonempty
      exact ⟨v, Set.mem_univ v, hv⟩
  rw [Algebra.algebraMap_self_apply] at hc
  rw [← hc] at hv
  rw [← (isMennickeSymbol_powerResidueSymbol hn).map_shiftFst p t] at hp
  obtain ⟨x, hx⟩ := exists_dvd_snd_sub_pow_mul hn hp hv
  obtain ⟨p', -, hp'⟩ := hs.exists_eq_pow_of_dvd_snd_sub_pow_mul n (mem_span_singleton_self q)
    (mem_span_singleton.1 (p.shiftFst t).fst_sub_one_mem) hx
  exact ⟨p', by rw [← hs.map_shiftFst p t, hp']⟩

/-- Let `ℓ ^ j ∣ r(q)`, and let `v` be a prime above `ℓ` at which the level `(q)` is too shallow for
degree `ℓ ^ (j + 1)`. A symbol `[b/a]` of level `(q)` with `(b / a)_{ℓ ^ j} = 1` such that `b / q`
does not lie in `v` is an `ℓ ^ k`-th power for every `k`. -/
private theorem exists_mennickeGroupOf_eq_pow_of_mul_lt {ℓ j : ℕ} (hℓ : ℓ.Prime)
    [HasEnoughRootsOfUnity K (ℓ ^ (j + 1))]
    (hj : ℓ ^ j ∣ localDepthOrder K (span {q})) {v : HeightOneSpectrum (𝓞 K)}
    (hv : (ℓ : 𝓞 K) ∈ v.asIdeal)
    (hh : (ℓ - 1) * multiplicity v.asIdeal (span {q}) <
      v.asIdeal.ramificationIdx ℤ * ((j + 1) * (ℓ - 1) + 1))
    (p : MennickePair (span {q})) {b : 𝓞 K} (hb : p.snd = q * b) (hbv : b ∉ v.asIdeal)
    [NeZero (ℓ ^ j)] [HasEnoughRootsOfUnity K (ℓ ^ j)]
    (hp : p.powerResidueSymbol (ℓ ^ j) = 1) (k : ℕ) :
    ∃ p' : MennickePair (span {q}), MennickeGroup.of p = MennickeGroup.of p' ^ ℓ ^ k := by
  obtain rfl | hq := eq_or_ne q 0
  · have : Subsingleton (MennickeGroup (span {(0 : 𝓞 K)})) := by
      rw [span_singleton_zero]
      infer_instance
    exact ⟨p, Subsingleton.elim _ _⟩
  have : NeZero (ℓ ^ (j + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := .self bot_le
  have hb0 : b ≠ 0 := by rintro rfl; exact hbv (zero_mem _)
  have hp0 : p.snd ≠ 0 := hb ▸ mul_ne_zero hq hb0
  obtain ⟨r, N, hr, hrN⟩ := exists_forall_pow_ne_algebraMap hℓ hv hh
  -- `e ≡ r` modulo a power of `v`, and `e ≡ 1` modulo the part of `b` prime to `v`
  obtain ⟨B, hB, hvB⟩ := (FiniteMultiplicity.of_prime_left v.prime
    (show span {p.snd} ≠ 0 by simpa using hp0)).exists_eq_pow_mul_and_not_dvd
  have hB0 : B ≠ ⊥ := by
    rintro rfl
    exact hvB (dvd_zero _)
  have hvB' : IsCoprime v.asIdeal B := isCoprime_iff_codisjoint.2 <|
    v.isMaximal.out.not_le_iff_codisjoint.1 fun h ↦ hvB (dvd_iff_le.2 h)
  obtain ⟨e, -, her, heB⟩ := (hvB'.pow_left (m := N + 1)).exists_ne_zero_mk_eq_and_mk_eq
    (mul_ne_zero (pow_ne_zero _ v.ne_bot) hB0) (Ideal.Quotient.mk _ r) 1
  rw [Ideal.Quotient.eq] at her
  rw [← map_one (Ideal.Quotient.mk B), Ideal.Quotient.eq] at heB
  have hev : e ∉ v.asIdeal := fun h ↦ hr <| by
    simpa using sub_mem h (pow_le_self N.succ_ne_zero her)
  have hcop : IsCoprime p.snd e := by
    rw [← isCoprime_span_singleton_iff, hB]
    refine IsCoprime.mul_left (IsCoprime.pow_left ?_) ?_
    · exact isCoprime_iff_codisjoint.2 <| v.isMaximal.out.not_le_iff_codisjoint.1 fun h ↦
        hev ((span_singleton_le_iff_mem _).1 h)
    · exact isCoprime_iff_exists.2 ⟨1 - e, sub_mem_comm_iff.1 heB, e, mem_span_singleton_self e,
        by ring⟩
  refine exists_mennickeGroupOf_eq_pow_of_forall_pow_ne (⊥ : Submonoid (𝓞 K)) (j := j) hℓ p
    (mem_span_singleton_self q) (mem_span_singleton.1 p.snd_mem)
    (mem_span_singleton.1 p.fst_sub_one_mem) (by simpa using hcop) (fun 𝔪 _ h𝔪 ↦
      hrN e (pow_le_pow_right N.le_succ her) 𝔪 ?_) fun t c w hc hw _ ↦ ?_
  · rw [Algebra.algebraMap_self_apply, hb, under_def, Algebra.algebraMap_self, comap_id] at h𝔪
    have h0 : ¬ v.asIdeal ∣ span {b * e ^ ℓ ^ k} := fun h ↦ by
      rcases v.isPrime.mem_or_mem (dvd_span_singleton.1 h) with h | h
      · exact hbv h
      · exact hev (v.isPrime.mem_of_pow_mem _ h)
    rw [𝔪.exponent_eq_multiplicity, h𝔪, mul_assoc, ← span_singleton_mul_span_singleton,
      multiplicity_mul v.prime (.of_prime_left v.prime (mul_ne_zero (by simpa using hq)
        (by rintro h; exact h0 (h ▸ dvd_zero _)))), multiplicity_eq_zero_of_not_dvd h0, add_zero]
  · rw [Algebra.algebraMap_self_apply] at hc
    rw [← (isMennickeSymbol_powerResidueSymbol hj).map_shiftFst p t] at hp
    simpa using exists_dvd_snd_sub_pow_mul hj hp (hc ▸ hw)

end PowerReduction

section Symbol

variable {I J : Ideal (𝓞 K)} {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- **The power residue symbol on the universal Mennicke group.** If `n` divides the local-depth
order `r(I)`, the homomorphism `C_I →* μ_n(𝓞 K)` sends `[b/a]` to the power residue symbol
`(b / a)_n`. -/
def powerResidueSymbol (hn : n ∣ localDepthOrder K I) :
    MennickeGroup I →* rootsOfUnity n (𝓞 K) :=
  lift ⟨_, isMennickeSymbol_powerResidueSymbol hn⟩

@[simp]
theorem powerResidueSymbol_of (hn : n ∣ localDepthOrder K I) (p : MennickePair I) :
    powerResidueSymbol hn (of p) = p.powerResidueSymbol n :=
  lift_of _ p

/-- The power residue symbol maps `C_I` onto the `n`-th roots of unity. -/
theorem powerResidueSymbol_surjective (hn : n ∣ localDepthOrder K I) :
    Function.Surjective (powerResidueSymbol hn) := fun ζ ↦ by
  rcases eq_or_ne I ⊥ with rfl | hI
  · obtain rfl : n = 1 := by simpa using hn
    exact ⟨1, Subtype.ext (by simpa using ((mem_rootsOfUnity _ _).1 ζ.property).symm)⟩
  obtain ⟨p, rfl⟩ := MennickePair.powerResidueSymbol_surjective hI ζ
  exact ⟨of p, powerResidueSymbol_of hn p⟩

/-- The power residue symbol of degree `n` is compatible with the transition `C_J →* C_I` for
`J ≤ I`. -/
@[simp]
theorem powerResidueSymbol_ofLE (hJI : J ≤ I) (hn : n ∣ localDepthOrder K I)
    (hn' : n ∣ localDepthOrder K J) (x : MennickeGroup J) :
    powerResidueSymbol hn (ofLE hJI x) = powerResidueSymbol hn' x := by
  suffices h : (powerResidueSymbol hn).comp (ofLE hJI) = powerResidueSymbol hn' from
    DFunLike.congr_fun h x
  ext1 p
  rw [MonoidHom.comp_apply, ofLE_of, powerResidueSymbol_of, powerResidueSymbol_of]
  exact MennickePair.powerResidueSymbol_eq_of_dvd_sub rfl (by simp)

/-- **Change of degree.** For `n ∣ m ∣ r(I)`, the power of exponent `m / n` of the symbol of degree
`m` is the symbol of degree `n`. -/
@[simp]
theorem rootsOfUnityPowOfDvd_powerResidueSymbol {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity K m]
    (hnm : n ∣ m) (hm : m ∣ localDepthOrder K I) (x : MennickeGroup I) :
    rootsOfUnityPowOfDvd hnm (powerResidueSymbol hm x) =
      powerResidueSymbol (hnm.trans hm) x := by
  suffices h : (rootsOfUnityPowOfDvd hnm).comp (powerResidueSymbol hm) =
    powerResidueSymbol (hnm.trans hm) from DFunLike.congr_fun h x
  ext1 p
  rw [MonoidHom.comp_apply, powerResidueSymbol_of, powerResidueSymbol_of,
    MennickePair.rootsOfUnityPowOfDvd_powerResidueSymbol hnm
      ((p.coprime_absNorm_span_fst hm).coprime_dvd_right (Nat.div_dvd_of_dvd hnm))]

end Symbol

variable {I J : Ideal (𝓞 K)}

omit [IsTotallyComplex K] in
/-- The largest power of `ℓ` dividing `r(I)` divides `r(q)` for every `q ≠ 0` in `I`. -/
private theorem pow_localDepthExponent_dvd {q : 𝓞 K} (hqI : q ∈ I) (hq0 : q ≠ 0) (ℓ : ℕ) :
    ℓ ^ localDepthExponent K I ℓ ∣ localDepthOrder K (span {q}) := by
  rw [← factorization_localDepthOrder]
  exact (Nat.ordProj_dvd _ _).trans (localDepthOrder_dvd_of_le (by simpa using hq0)
    ((span_singleton_le_iff_mem _).2 hqI))

/-- Let `ℓ ^ j` be the largest power of the prime number `ℓ` dividing `r(I)`, and suppose that `K`
contains more roots of unity of `ℓ`-power order. For some `q ≠ 0` in `I`, every symbol `[b/a]` of
level `(q)` with `(b / a)_{ℓ ^ j} = 1` is an `ℓ ^ k`-th power for all `k`. -/
private theorem exists_forall_exists_mennickeGroupOf_eq_pow_of_localDepthExponent_lt
    (hI : I ≠ ⊥) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hlt : localDepthExponent K I ℓ < (torsionOrder K).factorization ℓ)
    [NeZero (ℓ ^ localDepthExponent K I ℓ)]
    [HasEnoughRootsOfUnity K (ℓ ^ localDepthExponent K I ℓ)]
    [HasEnoughRootsOfUnity K (ℓ ^ (localDepthExponent K I ℓ + 1))] :
    ∃ q ∈ I, q ≠ 0 ∧ ∀ p : MennickePair (span {q}),
      p.powerResidueSymbol (ℓ ^ localDepthExponent K I ℓ) = 1 →
        ∀ k : ℕ, ∃ p' : MennickePair (span {q}), of p = of p' ^ ℓ ^ k := by
  -- The level is too shallow for degree `ℓ ^ (j + 1)` at some prime `v` above `ℓ`.
  have h := mt (le_localDepthExponent_iff_ramificationIdx_mul_le (I := I) (p := ℓ)
    (Nat.succ_ne_zero _)).2 (Nat.not_succ_le_self (localDepthExponent K I ℓ))
  push Not at h
  obtain ⟨P, hP, hPI⟩ := h hlt
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hPp := hP.1
  have hPℓ : (ℓ : 𝓞 K) ∈ P := (liesOver_span_natCast_iff hPp.ne_top).1 hP.2
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hPp, by
    rintro rfl
    exact hℓ.ne_zero (by simpa using hPℓ)⟩
  obtain ⟨q, hqI, hq0, hqv⟩ :=
    exists_mem_multiplicity_span_singleton_eq v.asIdeal hI
  refine ⟨q, hqI, hq0, fun p hp k ↦ ?_⟩
  have hqv' : (ℓ - 1) * multiplicity v.asIdeal (span {q}) <
      v.asIdeal.ramificationIdx ℤ * ((localDepthExponent K I ℓ + 1) * (ℓ - 1) + 1) := by
    rwa [hqv, ← Ideal.count_normalizedFactors_eq_multiplicity]
  have hdvd := pow_localDepthExponent_dvd hqI hq0 ℓ
  have key := exists_mennickeGroupOf_eq_pow_of_mul_lt hℓ hdvd hPℓ hqv'
  -- Without changing the symbol, `b / q` can be assumed not to lie in `v`.
  obtain ⟨b, hb⟩ := mem_span_singleton.1 p.snd_mem
  by_cases hbv : b ∈ v.asIdeal
  · have hqq := mem_span_singleton_self q
    rw [← (isMennickeSymbol_of (I := span {q})).map_shiftSnd p q hqq]
    refine key _ (b := b + p.fst) (by rw [MennickePair.shiftSnd_snd, hb]; ring) (fun h ↦ ?_)
      (by rw [(isMennickeSymbol_powerResidueSymbol hdvd).map_shiftSnd, hp]) k
    obtain ⟨s, t, hst⟩ := p.isCoprime
    refine hPp.ne_top ((eq_top_iff_one _).2 (hst ▸ add_mem (mul_mem_left _ s ?_)
      (mul_mem_left _ t (hb ▸ mul_mem_left _ q hbv))))
    simpa using sub_mem h hbv
  · exact key p hb hbv hp k

/-- An element of `C_I` with trivial symbol of degree `r(I)` is an `ℓ ^ n`-th power, where `ℓ ^ n`
is the largest power of the prime number `ℓ` dividing the number of roots of unity in `K`. -/
private theorem exists_eq_pow_ordProj_of_powerResidueSymbol_eq_one {x : MennickeGroup I}
    (hx : powerResidueSymbol dvd_rfl x = 1) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ y, x = y ^ ordProj[ℓ] (torsionOrder K) := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact ⟨1, Subsingleton.elim _ _⟩
  have hroots {k : ℕ} (hk : k ≤ (torsionOrder K).factorization ℓ) :
      HasEnoughRootsOfUnity K (ℓ ^ k) :=
    have := NeZero.mk (torsionOrder_ne_zero K)
    .of_dvd (n := torsionOrder K) K ((pow_dvd_pow ℓ hk).trans (Nat.ordProj_dvd _ _))
  have hjn := localDepthExponent_le_factorization I ℓ
  have := hroots hjn
  have : NeZero (ℓ ^ localDepthExponent K I ℓ) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  -- It is enough to treat a principal level `(q)` with `q ∈ I`.
  obtain ⟨q, hqI, hq0, h⟩ : ∃ q ∈ I, q ≠ 0 ∧ ∀ p : MennickePair (span {q}),
      p.powerResidueSymbol (ℓ ^ localDepthExponent K I ℓ) = 1 →
        ∃ p' : MennickePair (span {q}), of p = of p' ^ ordProj[ℓ] (torsionOrder K) := by
    rcases hjn.eq_or_lt with h | hlt
    · obtain ⟨q, hqI, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      rw [← h]
      exact ⟨q, hqI, hq0, exists_mennickeGroupOf_eq_pow_of_dvd
        (pow_localDepthExponent_dvd hqI hq0 ℓ)⟩
    · have := hroots (Nat.succ_le_of_lt hlt)
      obtain ⟨q, hqI, hq0, h⟩ :=
        exists_forall_exists_mennickeGroupOf_eq_pow_of_localDepthExponent_lt hI hℓ hlt
      exact ⟨q, hqI, hq0, fun p hp ↦ h p hp _⟩
  have hle : span {q} ≤ I := (span_singleton_le_iff_mem _).2 hqI
  have hJ : span {q} ≠ ⊥ := by simpa using hq0
  obtain ⟨y, rfl⟩ := ofLE_surjective hle hJ x
  obtain ⟨p, -, rfl⟩ := exists_snd_ne_zero hJ y
  have hjI : ℓ ^ localDepthExponent K I ℓ ∣ localDepthOrder K I := by
    rw [← factorization_localDepthOrder]
    exact Nat.ordProj_dvd _ _
  have hjJ := pow_localDepthExponent_dvd hqI hq0 ℓ
  obtain ⟨p', hp'⟩ := h p <| by
    rw [← powerResidueSymbol_of hjJ, ← powerResidueSymbol_ofLE hle hjI hjJ,
      ← rootsOfUnityPowOfDvd_powerResidueSymbol hjI dvd_rfl, hx, map_one]
  exact ⟨ofLE hle (of p'), by rw [hp', map_pow]⟩

/-- **The power residue symbol is the universal Mennicke symbol**: it is injective on `C_I`. -/
private theorem powerResidueSymbol_injective :
    Function.Injective (powerResidueSymbol (I := I) dvd_rfl) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ orderOf_eq_one_iff.1 <|
    Nat.eq_one_iff_not_exists_prime_dvd.2 fun ℓ hℓ hdvd ↦ ?_
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := .self bot_le
  obtain ⟨y, rfl⟩ := exists_eq_pow_ordProj_of_powerResidueSymbol_eq_one hx hℓ
  refine Nat.not_dvd_ordCompl hℓ (torsionOrder_ne_zero K)
    (hdvd.trans (orderOf_dvd_of_pow_eq_one ?_))
  rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
  exact orderOf_dvd_iff_pow_eq_one.1
    (orderOf_mennickeGroup_dvd_torsionOrder (⊥ : Submonoid (𝓞 K)) y)

variable (I) in
/-- **The universal Mennicke group of a totally imaginary ring of integers.** For every ideal `I` of
`𝓞 K` the power residue symbol `[b/a] ↦ (b / a)_{r(I)}` is an isomorphism of `C_I` with the group of
`r(I)`-th roots of unity, where `r(I)` is the local-depth order. -/
def rootsOfUnityEquiv : MennickeGroup I ≃* rootsOfUnity (localDepthOrder K I) (𝓞 K) :=
  .ofBijective (powerResidueSymbol dvd_rfl)
    ⟨powerResidueSymbol_injective, powerResidueSymbol_surjective dvd_rfl⟩

/-- The isomorphism `C_I ≃* μ_{r(I)}(𝓞 K)` is the power residue symbol of degree `r(I)`. -/
theorem rootsOfUnityEquiv_apply (x : MennickeGroup I) :
    rootsOfUnityEquiv I x = powerResidueSymbol dvd_rfl x :=
  (rfl)

@[simp]
theorem rootsOfUnityEquiv_of (p : MennickePair I) :
    rootsOfUnityEquiv I (of p) = p.powerResidueSymbol (localDepthOrder K I) := by
  rw [rootsOfUnityEquiv_apply, powerResidueSymbol_of]

@[simp]
theorem rootsOfUnityEquiv_symm_powerResidueSymbol (p : MennickePair I) :
    (rootsOfUnityEquiv I).symm (p.powerResidueSymbol (localDepthOrder K I)) = of p := by
  rw [MulEquiv.symm_apply_eq, rootsOfUnityEquiv_of]

/-- Two symbols `[b/a]` and `[b'/a']` in `C_I` agree if and only if their power residue symbols of
degree `r(I)` agree. -/
theorem of_eq_of_iff_powerResidueSymbol_eq {p p' : MennickePair I} :
    of p = of p' ↔ p.powerResidueSymbol (localDepthOrder K I) =
      p'.powerResidueSymbol (localDepthOrder K I) := by
  rw [← rootsOfUnityEquiv_of, ← rootsOfUnityEquiv_of, EmbeddingLike.apply_eq_iff_eq]

/-- A symbol `[b/a]` in `C_I` is trivial if and only if `(b / a)_{r(I)} = 1`. -/
theorem of_eq_one_iff_powerResidueSymbol_eq_one {p : MennickePair I} :
    of p = 1 ↔ p.powerResidueSymbol (localDepthOrder K I) = 1 := by
  rw [← rootsOfUnityEquiv_of, EmbeddingLike.map_eq_one_iff]

variable (I) in
/-- **The order of the universal Mennicke group** `C_I` is the local-depth order `r(I)`. -/
@[simp]
theorem natCard_eq_localDepthOrder : Nat.card (MennickeGroup I) = localDepthOrder K I := by
  rw [Nat.card_congr (rootsOfUnityEquiv I).toEquiv, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- The universal Mennicke group of a totally imaginary ring of integers is cyclic. -/
instance isCyclic : IsCyclic (MennickeGroup I) :=
  (rootsOfUnityEquiv I).isCyclic.2 inferInstance

/-- The universal Mennicke group `C_I` is trivial if and only if `r(I) = 1`. -/
theorem subsingleton_iff_localDepthOrder_eq_one :
    Subsingleton (MennickeGroup I) ↔ localDepthOrder K I = 1 := by
  rw [← natCard_eq_localDepthOrder I, Nat.card_eq_one_iff_unique, and_iff_left ⟨1⟩]

/-- **The transitions are power maps.** Under the isomorphisms with groups of roots of unity, the
transition `C_J →* C_I` for `J ≤ I` is `z ↦ z ^ (r(J) / r(I))`. For `J ≠ 0` the divisibility
`r(I) ∣ r(J)` is `TauCeti.NumberField.localDepthOrder_dvd_of_le`. -/
theorem rootsOfUnityPowOfDvd_rootsOfUnityEquiv (hJI : J ≤ I)
    (h : localDepthOrder K I ∣ localDepthOrder K J) (x : MennickeGroup J) :
    rootsOfUnityPowOfDvd h (rootsOfUnityEquiv J x) = rootsOfUnityEquiv I (ofLE hJI x) := by
  rw [rootsOfUnityEquiv_apply, rootsOfUnityEquiv_apply, rootsOfUnityPowOfDvd_powerResidueSymbol,
    powerResidueSymbol_ofLE hJI dvd_rfl h]

/-- The transition `C_J →* C_I` for `J ≤ I` is bijective if and only if `r(J) = r(I)`. -/
theorem ofLE_bijective_iff_localDepthOrder_eq (hJI : J ≤ I) :
    Function.Bijective (ofLE hJI) ↔ localDepthOrder K J = localDepthOrder K I := by
  refine ⟨fun h ↦ by simpa using Nat.card_congr (Equiv.ofBijective _ h), fun h ↦ ?_⟩
  rcases eq_or_ne J ⊥ with rfl | hJ
  · have := subsingleton_iff_localDepthOrder_eq_one.2 (h.symm.trans localDepthOrder_bot)
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  · have := Finite.of_equiv _ (rootsOfUnityEquiv J).toEquiv.symm
    exact (Nat.bijective_iff_surjective_and_card _).2 ⟨ofLE_surjective hJI hJ, by simpa using h⟩

end Ideal.MennickeGroup

namespace TauCeti

variable {n : ℕ} {I J : Ideal (𝓞 K)}

variable (I) in
/-- **`SK₁(𝓞 K, I)` of a totally imaginary number field** is the group of `r(I)`-th roots of unity.
The isomorphism sends the class of a matrix of `SL₂(𝓞 K, I)` with first row `(a, b)` to the power
residue symbol `(b / a)_{r(I)}`. -/
def specialIdealAlgebraicK1.rootsOfUnityEquiv :
    specialIdealAlgebraicK1 I.toTwoSided ≃* rootsOfUnity (localDepthOrder K I) (𝓞 K) :=
  (mennickeGroupEquiv I).symm.trans (MennickeGroup.rootsOfUnityEquiv I)

@[simp]
theorem specialIdealAlgebraicK1.rootsOfUnityEquiv_ofMennickeGroup (x : MennickeGroup I) :
    rootsOfUnityEquiv I (ofMennickeGroup I x) = MennickeGroup.rootsOfUnityEquiv I x := by
  rw [rootsOfUnityEquiv, MulEquiv.trans_apply, mennickeGroupEquiv_symm_ofMennickeGroup]

/-- The isomorphism `SK₁(𝓞 K, I) ≃* μ_{r(I)}(𝓞 K)` sends the symbol `[b/a]` to `(b / a)_{r(I)}`. -/
@[simp]
theorem specialIdealAlgebraicK1.rootsOfUnityEquiv_mennickeSymbol (p : MennickePair I) :
    rootsOfUnityEquiv I (mennickeSymbol I p) = p.powerResidueSymbol (localDepthOrder K I) := by
  rw [← ofMennickeGroup_of, rootsOfUnityEquiv_ofMennickeGroup, MennickeGroup.rootsOfUnityEquiv_of]

/-- The isomorphism `SK₁(𝓞 K, I) ≃* μ_{r(I)}(𝓞 K)` sends the class of a matrix of `SL₂(𝓞 K, I)` with
first row `(a, b)` to `(b / a)_{r(I)}`. -/
@[simp]
theorem specialIdealAlgebraicK1.rootsOfUnityEquiv_mkSL_two
    (g : (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    rootsOfUnityEquiv I (mkSL 2 I g) =
      (MennickePair.ofSL g).powerResidueSymbol (localDepthOrder K I) := by
  rw [← mennickeSymbol_ofSL, rootsOfUnityEquiv_mennickeSymbol]

/-- **The transitions of `SK₁` are power maps.** For `J ≤ I` the homomorphism
`SK₁(𝓞 K, J) →* SK₁(𝓞 K, I)` becomes `z ↦ z ^ (r(J) / r(I))`. -/
theorem specialIdealAlgebraicK1.rootsOfUnityPowOfDvd_rootsOfUnityEquiv (hJI : J ≤ I)
    (h : localDepthOrder K I ∣ localDepthOrder K J) (x : specialIdealAlgebraicK1 J.toTwoSided) :
    rootsOfUnityPowOfDvd h (rootsOfUnityEquiv J x) =
      rootsOfUnityEquiv I (map (RingHom.id _) (Ideal.toTwoSided_le_comap_toTwoSided_iff.2
        (hJI.trans (Ideal.comap_id I).ge)) x) := by
  obtain ⟨x, rfl⟩ := (mennickeGroupEquiv J).surjective x
  rw [mennickeGroupEquiv_apply, rootsOfUnityEquiv_ofMennickeGroup,
    MennickeGroup.rootsOfUnityPowOfDvd_rootsOfUnityEquiv hJI, ← MonoidHom.comp_apply,
    map_id_comp_ofMennickeGroup hJI, MonoidHom.comp_apply, rootsOfUnityEquiv_ofMennickeGroup]

variable (I) in
/-- The order of `SK₁(𝓞 K, I)` is the local-depth order `r(I)`. -/
@[simp]
theorem specialIdealAlgebraicK1.natCard_eq_localDepthOrder :
    Nat.card (specialIdealAlgebraicK1 I.toTwoSided) = localDepthOrder K I := by
  rw [← Nat.card_congr (mennickeGroupEquiv I).toEquiv, MennickeGroup.natCard_eq_localDepthOrder]

/-- The group `SK₁(𝓞 K, I)` of a totally imaginary number field is cyclic. -/
instance specialIdealAlgebraicK1.isCyclic : IsCyclic (specialIdealAlgebraicK1 I.toTwoSided) :=
  (rootsOfUnityEquiv I).isCyclic.2 inferInstance

section FiniteRank

variable [Fact (3 ≤ n)]

variable (n I) in
/-- **The finite-rank defect of a totally imaginary number field**: for `n ≥ 3` the quotient
`SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)` is the group of `r(I)`-th roots of unity. -/
def unstableSpecialIdealAlgebraicK1.rootsOfUnityEquiv :
    unstableSpecialIdealAlgebraicK1 n I ≃* rootsOfUnity (localDepthOrder K I) (𝓞 K) :=
  (mennickeGroupEquiv n I).symm.trans (MennickeGroup.rootsOfUnityEquiv I)

@[simp]
theorem unstableSpecialIdealAlgebraicK1.rootsOfUnityEquiv_mennickeGroupEquiv
    (x : MennickeGroup I) :
    rootsOfUnityEquiv n I (mennickeGroupEquiv n I x) = MennickeGroup.rootsOfUnityEquiv I x := by
  rw [rootsOfUnityEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- The isomorphism `SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I) ≃* μ_{r(I)}(𝓞 K)` sends the class of the extension by
the identity of a matrix of `SL₂(𝓞 K, I)` with first row `(a, b)` to `(b / a)_{r(I)}`. -/
@[simp]
theorem unstableSpecialIdealAlgebraicK1.rootsOfUnityEquiv_mk_extendSLKer
    (g : (Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    rootsOfUnityEquiv n I (mk n I ((Fin.castLEEmb (Nat.le_of_succ_le
      (Fact.out : 3 ≤ n))).extendSLKer (Ideal.Quotient.mk I) g)) =
      (MennickePair.ofSL g).powerResidueSymbol (localDepthOrder K I) := by
  rw [← mennickeGroupEquiv_of_ofSL, rootsOfUnityEquiv_mennickeGroupEquiv,
    MennickeGroup.rootsOfUnityEquiv_of]

/-- The isomorphisms of `SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)` and of `SK₁(𝓞 K, I)` with `μ_{r(I)}(𝓞 K)` are
compatible with stabilization. -/
@[simp]
theorem unstableSpecialIdealAlgebraicK1.rootsOfUnityEquiv_toStable
    (x : unstableSpecialIdealAlgebraicK1 n I) :
    specialIdealAlgebraicK1.rootsOfUnityEquiv I (toStable n I x) = rootsOfUnityEquiv n I x := by
  obtain ⟨x, rfl⟩ := (mennickeGroupEquiv n I).surjective x
  rw [toStable_mennickeGroupEquiv, rootsOfUnityEquiv_mennickeGroupEquiv,
    specialIdealAlgebraicK1.rootsOfUnityEquiv_ofMennickeGroup]

/-- **The transitions in finite rank are power maps.** For `n ≥ 3` and `J ≤ I` the homomorphism
`SLₙ(𝓞 K, J) ⧸ Eₙ(𝓞 K, J) →* SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)` becomes `z ↦ z ^ (r(J) / r(I))`. -/
theorem unstableSpecialIdealAlgebraicK1.rootsOfUnityPowOfDvd_rootsOfUnityEquiv (hJI : J ≤ I)
    (h : localDepthOrder K I ∣ localDepthOrder K J) (x : unstableSpecialIdealAlgebraicK1 n J) :
    rootsOfUnityPowOfDvd h (rootsOfUnityEquiv n J x) =
      rootsOfUnityEquiv n I (map (RingHom.id _) (hJI.trans (Ideal.comap_id I).ge) x) := by
  rw [← rootsOfUnityEquiv_toStable, ← rootsOfUnityEquiv_toStable, toStable_map,
    specialIdealAlgebraicK1.rootsOfUnityPowOfDvd_rootsOfUnityEquiv hJI]

variable (n I) in
/-- For `n ≥ 3` the order of `SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)` is the local-depth order `r(I)`. -/
@[simp]
theorem unstableSpecialIdealAlgebraicK1.natCard_eq_localDepthOrder :
    Nat.card (unstableSpecialIdealAlgebraicK1 n I) = localDepthOrder K I := by
  rw [← Nat.card_congr (mennickeGroupEquiv n I).toEquiv, MennickeGroup.natCard_eq_localDepthOrder]

/-- For `n ≥ 3` the quotient `SLₙ(𝓞 K, I) ⧸ Eₙ(𝓞 K, I)` is cyclic. -/
instance unstableSpecialIdealAlgebraicK1.isCyclic :
    IsCyclic (unstableSpecialIdealAlgebraicK1 n I) :=
  (rootsOfUnityEquiv n I).isCyclic.2 inferInstance

end FiniteRank

/-- **Relative elementary generation over a totally imaginary ring of integers.** For `n ≥ 3`, every
matrix of `SLₙ(𝓞 K)` congruent to the identity modulo `I` lies in the relative elementary subgroup
`Eₙ(𝓞 K, I)` if and only if the local-depth order `r(I)` is `1`. The condition fails at the level
`(m ^ 2)`, where `m ≥ 2` is the number of roots of unity in `K`: the local-depth order is then `m`,
by `TauCeti.NumberField.localDepthOrder_span_torsionOrder_sq`. -/
theorem comap_toGL_relativeElementarySubgroupGL_eq_ker_map_quotientMk_iff_localDepthOrder_eq_one
    (hn : 3 ≤ n) :
    (relativeElementarySubgroupGL (Fin n) I.toTwoSided).comap Matrix.SpecialLinearGroup.toGL =
      (Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker ↔
        localDepthOrder K I = 1 := by
  rw [comap_toGL_relativeElementarySubgroupGL_eq_ker_map_quotientMk_iff hn,
    MennickeGroup.subsingleton_iff_localDepthOrder_eq_one]

end TauCeti
