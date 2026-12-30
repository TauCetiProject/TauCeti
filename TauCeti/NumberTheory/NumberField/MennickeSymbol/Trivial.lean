/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.MennickeSymbol.Basic
import Mathlib.Algebra.Field.Shrink
import TauCeti.GroupTheory.Divisible.Prime
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerNonresidue
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.MennickeSymbol.Exponent
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic
import TauCeti.RingTheory.DedekindDomain.Localization.Basic
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.MennickeSymbol.PowerReduction

/-!
# Triviality of the universal Mennicke group of an arithmetic ring

Let `K` be a number field and `A` a localization of `𝓞 K`, for instance a ring of `S`-integers. This
file shows that the universal Mennicke group `C_I` of an ideal `I` of `A` is trivial if `K` has a
real place or if some prime of `𝓞 K` generates the unit ideal of `A`, and that `C_A` is always
trivial. In the remaining case, `A = 𝓞 K` for a totally imaginary `K`, Bass, Milnor and Serre show
that `C_I` is cyclic and nontrivial for small `I`.

The proof is the power reduction of Bass, Milnor and Serre. The group `C_I` is killed by the number
`m` of roots of unity in `K` (`NumberField.orderOf_mennickeGroup_dvd_torsionOrder`), so it is enough
that every symbol `[b/a]` is an `ℓ`-th power for every prime number `ℓ ∣ m`. Let `q ∈ I` divide `b`
and `a - 1`. Suppose that `e ∈ 𝓞 K` is prime to `b` and is not an `ℓ`-th power in the ray class
field of the modulus with finite part `(b e ^ ℓ)` and no real place. Without changing the symbol,
`a` can then be replaced by a generator of a prime of `𝓞 K` modulo which `e` is not an `ℓ`-th power,
with `q e ^ ℓ ∣ a - 1`, and `[b/a]` is an `ℓ`-th power by
`Ideal.IsMennickeSymbol.exists_eq_pow_of_forall_not_dvd_pow_sub`.

There are three choices of `e`, by the ramification of `e ^ (1/ℓ)`:

* `e = -1` if `K` has a real place. Then `ℓ = 2`, and the ray class field has a real place;
* a uniformizer `e` at a prime `v` that generates the unit ideal of `A`;
* `e ≡ 1 + π` modulo `v²`, for a uniformizer `π` at a prime `v` above `ℓ` with `b ∉ v`. For `I = A`
  the last condition is achieved by replacing `b` by `b + a`, if necessary.

## Main results

* `NumberField.subsingleton_mennickeGroup`: `C_I` is trivial if `K` has a real place or if some
  prime of `𝓞 K` generates the unit ideal of `A`.
* `NumberField.subsingleton_mennickeGroup_top`: `C_A` is trivial.

## Implementation notes

The class fields of Tau Ceti are constructed for fields in `Type`, so the proof is carried out for
such fields and the result is transported along `Shrink.ringEquiv K`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, Theorems 3.5 and
  3.6.
-/

public section

open Ideal IsDedekindDomain NumberField.Units TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields

namespace NumberField

section Reduction

variable {K : Type} [Field K] [NumberField K] {A : Type*} [CommRing A] [Algebra (𝓞 K) A]
  (M : Submonoid (𝓞 K)) [IsLocalization M A] {I : Ideal A}

include M in
/-- Let `a` and `b ≠ 0` be coprime, let `q` divide `b` and `a - 1`, and let `e ≠ 0` be prime to `b`.
Some `a + t b` is `≡ 1` modulo `q e` and is congruent modulo `b e` to a nonzero element of `𝓞 K`
prime to the contraction of `(b e)`. -/
private theorem exists_add_mul_sub_mem_span [IsDomain A] {a b q e : A} (hb : b ≠ 0) (he : e ≠ 0)
    (hab : IsCoprime a b) (hqb : q ∣ b) (hqa : q ∣ a - 1) (hbe : IsCoprime b e) :
    ∃ (t : A) (c : 𝓞 K), c ≠ 0 ∧ q * e ∣ a + t * b - 1 ∧
      IsCoprime (span {c}) ((span {b * e}).under (𝓞 K)) ∧
      algebraMap (𝓞 K) A c - (a + t * b) ∈ span {b * e} := by
  obtain ⟨u, w, huw⟩ := hbe
  obtain ⟨b, rfl⟩ := hqb
  obtain ⟨d, hd⟩ := hqa
  have hJ : span {q * b * e} ≠ ⊥ := by simpa using ⟨by simpa using hb, he⟩
  have hdvd : q * e ∣ a + -(d * u * q) * (q * b) - 1 :=
    ⟨d * w, by linear_combination hd - d * q * huw⟩
  obtain ⟨c, hc⟩ := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization A M hJ
    (Ideal.Quotient.mk _ (a + -(d * u * q) * (q * b)))
  replace hc := Ideal.Quotient.eq.mp ((Ideal.Quotient.mk_algebraMap _ _ c).trans hc)
  have hcop : IsCoprime (algebraMap (𝓞 K) A c) (q * b * e) := by
    obtain ⟨s, hs⟩ := mem_span_singleton'.mp hc
    have h : IsCoprime (a + -(d * u * q) * (q * b)) (q * b * e) := by
      refine (hab.add_mul_right_left _).mul_right ?_
      obtain ⟨s, hs⟩ := (dvd_mul_left e q).trans hdvd
      exact ⟨1, -s, by linear_combination hs⟩
    convert h.add_mul_right_left s using 1
    linear_combination -hs
  have hcop' := Ring.HasFiniteQuotients.isCoprime_under_of_isCoprime_map A M (I := span {c}) hJ (by
    rwa [Ideal.map_span, Set.image_singleton, isCoprime_span_singleton_iff])
  -- If `c = 0`, coprimality makes the contraction the unit ideal, and `1` serves as well.
  obtain rfl | hc0 := eq_or_ne c 0
  · have htop : (span {q * b * e}).under (𝓞 K) = ⊤ := by simpa [isCoprime_iff_sup_eq] using hcop'
    have htop' : span {q * b * e} = ⊤ := by
      rw [← IsLocalization.map_under M A (span {q * b * e}), htop, Ideal.map_top]
    exact ⟨_, 1, one_ne_zero, hdvd, by simp [isCoprime_iff_sup_eq], htop' ▸ Submodule.mem_top⟩
  · exact ⟨_, c, hc0, hdvd, hcop', hc⟩

include M in
/-- A generator `c` of a prime `v` of `𝓞 K` that is not a unit of `A` generates a maximal ideal
of `A` lying over `v`. -/
private theorem under_span_eq_and_isMaximal {v : HeightOneSpectrum (𝓞 K)} {c : 𝓞 K}
    (hc : v.asIdeal = span {c}) (hu : ¬ IsUnit (algebraMap (𝓞 K) A c)) :
    (span {algebraMap (𝓞 K) A c}).under (𝓞 K) = v.asIdeal ∧
      (span {algebraMap (𝓞 K) A c}).IsMaximal := by
  have hv := v.isMaximal
  have hne : span {algebraMap (𝓞 K) A c} ≠ ⊤ := by simpa [span_singleton_eq_top] using hu
  have hunder : (span {algebraMap (𝓞 K) A c}).under (𝓞 K) = v.asIdeal := by
    refine (hv.eq_of_le (comap_ne_top _ hne) ?_).symm
    rw [hc, span_singleton_le_iff_mem, mem_comap]
    exact mem_span_singleton_self _
  have : ((span {algebraMap (𝓞 K) A c}).under (𝓞 K)).IsMaximal := hunder ▸ hv
  exact ⟨hunder, IsLocalization.isMaximal_of_isMaximal_under M A _⟩

include M in
/-- **Choice of the denominator.** Let `K` contain the `ℓ`-th roots of unity and let `(a, b)` be a
pair of level `I` with `b ≠ 0`. Let `q` divide `b` and `a - 1`, and let `e ∈ 𝓞 K` be prime to `b`
and not an `ℓ`-th power in the ray class field of the modulus with finite part the contraction of
`(b e ^ ℓ)` and no real place. Then some `a + t b` is `≡ 1` modulo `q e ^ ℓ` and is a generator of a
prime of `𝓞 K` modulo which `e` is not an `ℓ`-th power. -/
private theorem exists_shiftFst_fst_eq_of_forall_pow_ne [IsDomain A] {ℓ : ℕ}
    [HasEnoughRootsOfUnity (𝓞 K) ℓ] (p : MennickePair I) (hb : p.snd ≠ 0) {q : A}
    (hqb : q ∣ p.snd) (hqa : q ∣ p.fst - 1) {e : 𝓞 K} (he0 : e ≠ 0)
    (hbe : IsCoprime p.snd (algebraMap (𝓞 K) A e))
    (he : ∀ 𝔪 : Modulus K, 𝔪.infinitePart = ∅ →
      𝔪.finitePart = (span {p.snd * algebraMap (𝓞 K) A e ^ ℓ}).under (𝓞 K) →
        ∀ x : 𝓞 (rayClassField 𝔪), x ^ ℓ ≠ algebraMap (𝓞 K) _ e) :
    ∃ (t : A) (c : 𝓞 K) (v : HeightOneSpectrum (𝓞 K)),
      (p.shiftFst t).fst = algebraMap (𝓞 K) A c ∧ v.asIdeal = span {c} ∧
        (∀ x : 𝓞 K, x ^ ℓ - e ∉ v.asIdeal) ∧
          q * algebraMap (𝓞 K) A e ^ ℓ ∣ (p.shiftFst t).fst - 1 := by
  have hinj := IsLocalization.injective A (IsLocalization.le_nonZeroDivisors_of_nontrivial M A)
  set E := algebraMap (𝓞 K) A e ^ ℓ
  replace he0 : E ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr he0)
  obtain ⟨t, c₀, hc₀, hdvd, hcop, hc₀t⟩ :=
    exists_add_mul_sub_mem_span M hb he0 p.isCoprime hqb hqa hbe.pow_right
  have h𝔣 : (span {p.snd * E}).under (𝓞 K) ≠ ⊥ := fun h ↦ mul_ne_zero hb he0 <| by
    rw [← span_singleton_eq_bot, ← IsLocalization.map_under M A (span {p.snd * E}), h,
      Ideal.map_bot]
  let 𝔪 : Modulus K := .ofIdeal _ h𝔣
  have hmem : span {c₀} ∈ integralIdealsPrimeTo 𝔪 := Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
      ⟨by simpa using hc₀, by simpa [𝔪] using isCoprime_iff_sup_eq.mp hcop⟩)
  -- A prime in the ray class of `(c₀)` has a generator `c ≡ c₀`.
  obtain ⟨v, ⟨hv, hvc⟩, hve⟩ := (infinite_setOf_idealClass_eq_and_forall_pow_sub_notMem 𝔪
    (he 𝔪 (by simp [𝔪]) (by simp [𝔪])) (idealClass 𝔪 ⟨_, hmem⟩)).nonempty
  obtain ⟨c, hc, hcc₀, -⟩ := exists_span_eq_of_idealClass_eq hmem hvc
  obtain ⟨s, hs⟩ := mem_span_singleton'.mp
    (add_mem (show algebraMap (𝓞 K) A c - algebraMap (𝓞 K) A c₀ ∈ span {p.snd * E} by
      simpa [𝔪] using hcc₀) hc₀t)
  obtain ⟨b, hb⟩ := hqb
  obtain ⟨d, hd⟩ := hdvd
  refine ⟨t + s * E, c, v, ?_, hc.symm, hve, d + s * b, ?_⟩
  · rw [MennickePair.shiftFst_fst]
    linear_combination hs
  · rw [MennickePair.shiftFst_fst]
    linear_combination hd + s * E * hb

include M in
/-- **Power reduction over an arithmetic ring.** Let `K` contain the `ℓ`-th roots of unity, for a
prime number `ℓ`, and let `(a, b)` be a pair of level `I` with `b ≠ 0`. Let `q ∈ I` divide `b` and
`a - 1`. If some `e ∈ 𝓞 K` prime to `b` is not an `ℓ`-th power in the ray class field of the modulus
with finite part the contraction of `(b e ^ ℓ)` and no real place, then `[b/a]` is an `ℓ`-th
power. -/
private theorem exists_of_eq_pow [IsDomain A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    [HasEnoughRootsOfUnity (𝓞 K) ℓ] (p : MennickePair I) (hb : p.snd ≠ 0) {q : A} (hq : q ∈ I)
    (hqb : q ∣ p.snd) (hqa : q ∣ p.fst - 1) {e : 𝓞 K} (he0 : e ≠ 0)
    (hbe : IsCoprime p.snd (algebraMap (𝓞 K) A e))
    (he : ∀ 𝔪 : Modulus K, 𝔪.infinitePart = ∅ →
      𝔪.finitePart = (span {p.snd * algebraMap (𝓞 K) A e ^ ℓ}).under (𝓞 K) →
        ∀ x : 𝓞 (rayClassField 𝔪), x ^ ℓ ≠ algebraMap (𝓞 K) _ e) :
    ∃ p' : MennickePair I, MennickeGroup.of p = MennickeGroup.of p' ^ ℓ := by
  have hinj := IsLocalization.injective A (IsLocalization.le_nonZeroDivisors_of_nontrivial M A)
  have hs := MennickeGroup.isMennickeSymbol_of (I := I)
  obtain ⟨t, c, v, hr, hc, hve, hdvd⟩ :=
    exists_shiftFst_fst_eq_of_forall_pow_ne M p hb hqb hqa he0 hbe he
  rw [← hs.map_shiftFst p t]
  generalize p.shiftFst t = r at hr hdvd
  by_cases hu : IsUnit (algebraMap (𝓞 K) A c)
  · exact ⟨.one, by rw [hs.map_eq_one_of_isUnit_fst (hr ▸ hu), hs.map_one, one_pow]⟩
  -- The residue field of `c` in `A` is that of `v`, in which `e` is not an `ℓ`-th power.
  obtain ⟨hunder, hmax⟩ := under_span_eq_and_isMaximal M hc hu
  rw [← hr] at hmax hunder
  have hr0 : span {r.fst} ≠ ⊥ := fun h ↦ v.ne_bot (by
    rw [← hunder, h]; exact comap_bot_of_injective _ hinj)
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  have := Ring.HasFiniteQuotients.finiteQuotient hr0
  have he' (x : A) : ¬ r.fst ∣ x ^ ℓ - algebraMap (𝓞 K) A e := fun hx ↦ by
    obtain ⟨y, hy⟩ := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization
      A M hr0 (Ideal.Quotient.mk _ x)
    replace hy := (Ideal.Quotient.mk_algebraMap (𝓞 K) (span {r.fst}) y).trans hy
    refine hve y ?_
    rw [← hunder, mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_pow, map_pow,
      hy, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton.mpr hx
  obtain ⟨p', -, hp'⟩ := hs.exists_eq_pow_of_forall_not_dvd_pow_sub hℓ he' hq hdvd
  exact ⟨p', hp'⟩

include M in
/-- A nonzero ideal of `A` does not lie over a prime of `𝓞 K` that generates the unit ideal. -/
private theorem not_under_le_of_map_eq_top {v : HeightOneSpectrum (𝓞 K)}
    (h : v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤) {J : Ideal A} (hJ : J ≠ ⊥) :
    ¬ J.under (𝓞 K) ≤ v.asIdeal := fun hle ↦ v.isPrime.ne_top <| by
  have := isCoprime_iff_sup_eq.mp (Ring.HasFiniteQuotients.isCoprime_under_of_isCoprime_map A M
    (I := v.asIdeal) hJ (by simp [h, isCoprime_iff_sup_eq]))
  rwa [sup_eq_left.mpr hle] at this

include M in
/-- **The two choices of `e` at a prime.** Let `v` be a prime of `𝓞 K` and let `r ∈ 𝓞 K` satisfy
`ℓ r ∈ v`. If `v` generates the unit ideal of `A`, or if neither `r` nor `b` lies in `v`, then
`[b/a]` is an `ℓ`-th power: an element `e ≡ r ^ ℓ + π` modulo `v²`, for a uniformizer `π`, with
`e ≡ 1` modulo `b`, is not an `ℓ`-th power in an extension unramified at `v`. -/
private theorem exists_of_eq_pow_of_prime [IsDomain A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    [HasEnoughRootsOfUnity (𝓞 K) ℓ] (p : MennickePair I) (hb : p.snd ≠ 0) {q : A} (hq : q ∈ I)
    (hqb : q ∣ p.snd) (hqa : q ∣ p.fst - 1) {v : HeightOneSpectrum (𝓞 K)} {r : 𝓞 K}
    (hr : (ℓ : 𝓞 K) * r ∈ v.asIdeal)
    (hv : v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤ ∨
      r ∉ v.asIdeal ∧ ¬ (span {p.snd}).under (𝓞 K) ≤ v.asIdeal) :
    ∃ p' : MennickePair I, MennickeGroup.of p = MennickeGroup.of p' ^ ℓ := by
  have hinj := IsLocalization.injective A (IsLocalization.le_nonZeroDivisors_of_nontrivial M A)
  have hbv : ¬ (span {p.snd}).under (𝓞 K) ≤ v.asIdeal :=
    hv.elim (not_under_le_of_map_eq_top M · (by simpa using hb)) And.right
  have hb0 : (span {p.snd}).under (𝓞 K) ≠ ⊥ := fun h ↦ hbv (h ▸ bot_le)
  obtain ⟨π, hπ, hπ2⟩ : ∃ π ∈ v.asIdeal, π ∉ v.asIdeal ^ 2 := by
    simpa using exists_mem_pow_notMem_pow_succ v.asIdeal v.ne_bot v.isPrime.ne_top 1
  have hcop : IsCoprime (v.asIdeal ^ 2) ((span {p.snd}).under (𝓞 K)) :=
    IsCoprime.pow_left (isCoprime_iff_sup_eq.mpr (v.isMaximal.out.2 _ (left_lt_sup.mpr hbv)))
  obtain ⟨e, he0, he, heb⟩ := hcop.exists_ne_zero_mk_eq_and_mk_eq
    (mul_ne_zero (pow_ne_zero 2 v.ne_bot) hb0) (Ideal.Quotient.mk _ (r ^ ℓ + π)) 1
  rw [Ideal.Quotient.eq] at he
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_comap] at heb
  have h1 : e - r ^ ℓ ∈ v.asIdeal := by
    convert add_mem (pow_le_self two_ne_zero he) hπ using 1
    ring
  have h2 : e - r ^ ℓ ∉ v.asIdeal ^ 2 := fun h ↦ hπ2 <| by
    convert sub_mem h he using 1
    ring
  refine exists_of_eq_pow M hℓ p hb hq hqb hqa he0 ?_ fun 𝔪 _ h𝔪 x ↦
    (isAdmissibleModulus_rayClassField 𝔪).pow_ne_algebraMap hℓ.ne_one (v := v) ?_ hr h1 h2 x
  · obtain ⟨t, ht⟩ := mem_span_singleton'.mp heb
    exact ⟨-t, 1, by rw [map_sub, map_one] at ht; linear_combination -ht⟩
  rw [Modulus.mem_support_iff, dvd_iff_le, h𝔪]
  rcases hv with h | ⟨hrv, -⟩
  · refine not_under_le_of_map_eq_top M h ?_
    simpa using ⟨hb, fun h ↦ absurd h ((map_ne_zero_iff _ hinj).mpr he0)⟩
  · have hev : e ∉ v.asIdeal := fun h ↦
      hrv (v.isPrime.mem_of_pow_mem _ (by simpa using sub_mem h h1))
    refine fun hle ↦ hbv fun x hx ↦ (v.isPrime.mem_or_mem (hle (x := x * e ^ ℓ) ?_)).resolve_right
      fun h ↦ hev (v.isPrime.mem_of_pow_mem _ h)
    obtain ⟨t, ht⟩ := mem_span_singleton'.mp (mem_comap.mp hx)
    exact mem_comap.mpr (mem_span_singleton'.mpr ⟨t, by rw [map_mul, map_pow, ← ht]; ring⟩)

include M in
/-- `C_I` is trivial if all its elements are `ℓ`-th powers for all prime numbers `ℓ` dividing the
number of roots of unity in `K`. -/
private theorem subsingleton_mennickeGroup_of_forall_prime
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ torsionOrder K → HasEnoughRootsOfUnity (𝓞 K) ℓ →
      ∀ x : MennickeGroup I, ∃ y, x = y ^ ℓ) : Subsingleton (MennickeGroup I) := by
  have hm := torsionOrder_ne_zero K
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := surjective_pow_of_forall_prime_dvd hm (fun ℓ hℓ hdvd x ↦ by
    have := NeZero.mk hm
    obtain ⟨y, hy⟩ := h ℓ hℓ hdvd (.of_dvd (n := torsionOrder K) _ hdvd) x
    exact ⟨y, hy.symm⟩) x
  exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_mennickeGroup_dvd_torsionOrder M y)

include M in
/-- `NumberField.subsingleton_mennickeGroup` for number fields in `Type`. -/
private theorem subsingleton_mennickeGroup_zero
    (hK : (∃ w : InfinitePlace K, w.IsReal) ∨
      ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤) :
    Subsingleton (MennickeGroup I) := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · infer_instance
  have : Nontrivial A := (Submodule.nontrivial_iff A).mp ⟨I, ⊥, hI⟩
  have := IsLocalization.isDedekindDomain_of_nontrivial M A
  refine subsingleton_mennickeGroup_of_forall_prime M fun ℓ hℓ hdvd _ x ↦ ?_
  -- Descend to a principal level `(q)`, with nonzero second entry.
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hle : span {q} ≤ I := (span_singleton_le_iff_mem _).mpr hq
  have hJ : span {q} ≠ ⊥ := by simpa using hq0
  obtain ⟨y, rfl⟩ := MennickeGroup.ofLE_surjective hle hJ x
  obtain ⟨p, hb, rfl⟩ := MennickeGroup.exists_snd_ne_zero hJ y
  have hqb := mem_span_singleton.mp p.snd_mem
  have hqa := mem_span_singleton.mp p.fst_sub_one_mem
  obtain ⟨p', hp'⟩ : ∃ p' : MennickePair (span {q}),
      MennickeGroup.of p = MennickeGroup.of p' ^ ℓ := by
    rcases hK with ⟨w, hw⟩ | ⟨v, hv⟩
    · obtain rfl : ℓ = 2 :=
        (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
          (TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal hw ▸ hdvd)
      exact exists_of_eq_pow M hℓ p hb (mem_span_singleton_self q) hqb hqa (e := -1) (by simp)
        ⟨0, -1, by simp⟩ fun 𝔪 h𝔪 _ x hx ↦ (isAdmissibleModulus_rayClassField 𝔪).sq_ne_neg_one
          (w := ⟨w, hw⟩) (by simp [h𝔪]) x (by
            rw [map_neg, map_one] at hx
            simpa using congrArg RingOfIntegers.val hx)
    · exact exists_of_eq_pow_of_prime M hℓ p hb (mem_span_singleton_self q) hqb hqa (r := 0)
        (by simp) (.inl hv)
  exact ⟨_, by rw [hp', map_pow]⟩

include M in
/-- `NumberField.subsingleton_mennickeGroup_top` for number fields in `Type`. -/
private theorem subsingleton_mennickeGroup_top_zero :
    Subsingleton (MennickeGroup (⊤ : Ideal A)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim (⊥ : Ideal A) ⊤ ▸ inferInstance
  have := IsLocalization.isDedekindDomain_of_nontrivial M A
  refine subsingleton_mennickeGroup_of_forall_prime M fun ℓ hℓ _ _ x ↦ ?_
  obtain ⟨p, hb, rfl⟩ := MennickeGroup.exists_snd_ne_zero top_ne_bot x
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∈ v.asIdeal := by
    obtain ⟨Q, hQ, hQ0, hQℓ⟩ := exists_prime_ne_zero_liesOver (K := K) ℓ hℓ
    exact ⟨⟨Q, hQ, hQ0⟩, by
      simpa using (mem_of_liesOver Q (span {(ℓ : ℤ)}) _).mp (mem_span_singleton_self _)⟩
  have hmem {b : A} (hle : (span {b}).under (𝓞 K) ≤ v.asIdeal) :
      b ∈ v.asIdeal.map (algebraMap (𝓞 K) A) := by
    rw [← span_singleton_le_iff_mem, ← IsLocalization.map_under M A (span {b})]
    exact Ideal.map_mono hle
  -- It is enough to find a numerator that does not lie in `v`, if `v` survives in `A`.
  suffices ∃ p' : MennickePair (⊤ : Ideal A), MennickeGroup.of p' = MennickeGroup.of p ∧
      p'.snd ≠ 0 ∧ (v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤ ∨
        (1 : 𝓞 K) ∉ v.asIdeal ∧ ¬ (span {p'.snd}).under (𝓞 K) ≤ v.asIdeal) by
    obtain ⟨p', hp', hb', h⟩ := this
    obtain ⟨p'', h''⟩ := exists_of_eq_pow_of_prime M hℓ p' hb' Submodule.mem_top (one_dvd _)
      (one_dvd _) (r := 1) (by simpa) h
    exact ⟨_, hp'.symm.trans h''⟩
  by_cases htop : v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤
  · exact ⟨p, rfl, hb, .inl htop⟩
  have h1 : (1 : 𝓞 K) ∉ v.asIdeal := v.isPrime.one_notMem
  by_cases hle : (span {p.snd}).under (𝓞 K) ≤ v.asIdeal
  · -- Replace `b` by `b + a`: not both lie in `v A`.
    let r := p.shiftSnd 1 Submodule.mem_top
    have hr : r.snd ∉ v.asIdeal.map (algebraMap (𝓞 K) A) := fun h ↦ htop <| by
      have hfst : p.fst ∈ v.asIdeal.map (algebraMap (𝓞 K) A) := by
        simpa [r] using sub_mem h (hmem hle)
      obtain ⟨s, t, hst⟩ := p.isCoprime
      exact (eq_top_iff_one _).mpr
        (hst ▸ add_mem (mul_mem_left _ s hfst) (mul_mem_left _ t (hmem hle)))
    exact ⟨r, MennickeGroup.isMennickeSymbol_of.map_shiftSnd p 1 _,
      fun h ↦ hr (h ▸ zero_mem _), .inr ⟨h1, fun h ↦ hr (hmem h)⟩⟩
  · exact ⟨p, rfl, hb, .inr ⟨h1, hle⟩⟩

end Reduction

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [CommRing A] [Algebra (𝓞 K) A]
  (M : Submonoid (𝓞 K)) [IsLocalization M A] {I : Ideal A}

/-- A localization of the ring of integers of a number field is a localization of the ring of
integers of an isomorphic number field in `Type`. -/
private theorem exists_ringEquiv_isLocalization_map :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (e : K ≃+* K') (_ : Algebra (𝓞 K') A),
      (algebraMap (𝓞 K') A).comp (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 K') =
        algebraMap (𝓞 K) A ∧
      IsLocalization (M.map (RingOfIntegers.mapRingEquiv e)) A := by
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  let E := RingOfIntegers.mapRingEquiv e
  let := ((algebraMap (𝓞 K) A).comp E.symm.toRingHom).toAlgebra
  refine ⟨Shrink.{0} K, inferInstance, .of_ringEquiv K _ e, e, this, ?_,
    IsLocalization.isLocalization_of_base_ringEquiv M A E⟩
  ext x
  rw [RingHom.algebraMap_toAlgebra]
  exact congrArg (algebraMap (𝓞 K) A) (E.symm_apply_apply x)

include M in
/-- **Triviality of the universal Mennicke group.** Let `A` be a localization of the ring of
integers of a number field `K`. If `K` has a real place, or if some prime of `𝓞 K` generates the
unit ideal of `A`, then the universal Mennicke group `C_I` of every ideal `I` of `A` is trivial. -/
theorem subsingleton_mennickeGroup
    (hK : (∃ w : InfinitePlace K, w.IsReal) ∨
      ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.map (algebraMap (𝓞 K) A) = ⊤) :
    Subsingleton (MennickeGroup I) := by
  obtain ⟨_, _, _, e, _, halg, _⟩ := exists_ringEquiv_isLocalization_map M (A := A)
  refine subsingleton_mennickeGroup_zero (M.map (RingOfIntegers.mapRingEquiv e)) (hK.imp ?_ ?_)
  · exact fun ⟨w, hw⟩ ↦ ⟨w.comap (e.symm : _ →+* K), (InfinitePlace.isReal_comap_iff e.symm).mpr hw⟩
  · refine fun ⟨v, hv⟩ ↦ ⟨.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v, ?_⟩
    rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, Ideal.map_map, halg, hv]

include M in
/-- **The universal Mennicke group of the unit ideal of an arithmetic ring is trivial**, for every
localization `A` of the ring of integers of a number field. -/
theorem subsingleton_mennickeGroup_top : Subsingleton (MennickeGroup (⊤ : Ideal A)) := by
  obtain ⟨_, _, _, e, _, -, _⟩ := exists_ringEquiv_isLocalization_map M (A := A)
  exact subsingleton_mennickeGroup_top_zero (M.map (RingOfIntegers.mapRingEquiv e))

end NumberField
