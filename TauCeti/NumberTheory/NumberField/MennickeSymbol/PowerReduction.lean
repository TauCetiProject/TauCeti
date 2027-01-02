/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.RingTheory.MennickeSymbol.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerNonresidue
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.MennickeSymbol.PowerReduction

/-!
# Power reduction for Mennicke symbols over an arithmetic ring

Let `K` be a number field and `A` a localization of `𝓞 K`, for instance a ring of `S`-integers. This
file adapts the power reduction at a prime denominator
(`Ideal.IsMennickeSymbol.exists_eq_pow_of_forall_not_dvd_pow_sub`) to the symbols `[b/a]` in the
universal Mennicke group of an ideal `I` of `A`. It contains the two steps of Bass, Milnor and Serre
that use the arithmetic of `K`.

* The symbol `[b/a]` depends only on `a` modulo `b`. Let `q` divide `b` and `a - 1`, and let `E` be
  prime to `b`. In the residue class of `a` modulo `b` there is an element that is `≡ 1` modulo
  `q E` and generates a prime of `𝓞 K`. That prime may be required to lie in any set that meets
  every ray class modulo `b E`.
* Let `ℓ` be a prime number, let `K` contain the `ℓ ^ (j + 1)`-th roots of unity, and let `e ∈ 𝓞 K`
  be prime to `b` and not an `ℓ ^ (j + 1)`-th power in the ray class field of the modulus
  `b e ^ (ℓ ^ k)`. By Chebotarev's theorem the primes modulo which `e` is not an `ℓ ^ (j + 1)`-th
  power meet every ray class of that modulus. So `[b/a]` is an `ℓ ^ k`-th power, provided that
  `b / q` is an `ℓ ^ j`-th power modulo the prime generators in the class of `a`. For `j = 0` the
  last condition is empty.

## Main results

* `NumberField.exists_shiftFst_fst_eq`: the choice of the denominator.
* `NumberField.exists_mennickeGroupOf_eq_pow_of_forall_pow_ne`: the power reduction.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, the proofs of
  Theorems 3.5 and 3.6.
-/

public section

open Ideal IsDedekindDomain TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

namespace NumberField

section Denominator

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [CommRing A] [Algebra (𝓞 K) A]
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
/-- **Choice of the denominator.** Let `(a, b)` be a pair of level `I` with `b ≠ 0`, let `q` divide
`b` and `a - 1`, and let `E ≠ 0` be prime to `b`. Let `T` be a set of primes of `𝓞 K` that meets
every ray class of the modulus with finite part the contraction of `(b E)` and no real place. Then
some `a + t b` is `≡ 1` modulo `q E` and is a generator of a prime in `T`. -/
theorem exists_shiftFst_fst_eq (p : MennickePair I) (hb : p.snd ≠ 0) {q E : A}
    (hqb : q ∣ p.snd) (hqa : q ∣ p.fst - 1) (hE : E ≠ 0) (hbE : IsCoprime p.snd E)
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : ∀ 𝔪 : Modulus K, 𝔪.infinitePart = ∅ → 𝔪.finitePart = (span {p.snd * E}).under (𝓞 K) →
      ∀ g : RayClassGroup 𝔪, ∃ v ∈ T, ∃ hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪,
        idealClass 𝔪 ⟨v.asIdeal, hv⟩ = g) :
    ∃ (t : A) (c : 𝓞 K), ∃ v ∈ T, (p.shiftFst t).fst = algebraMap (𝓞 K) A c ∧
      v.asIdeal = span {c} ∧ q * E ∣ (p.shiftFst t).fst - 1 := by
  have := nontrivial_of_ne _ _ hb
  have := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (IsLocalization.le_nonZeroDivisors_of_nontrivial M A)
  obtain ⟨t, c₀, hc₀, hdvd, hcop, hc₀t⟩ :=
    exists_add_mul_sub_mem_span M hb hE p.isCoprime hqb hqa hbE
  have h𝔣 : (span {p.snd * E}).under (𝓞 K) ≠ ⊥ := fun h ↦ mul_ne_zero hb hE <| by
    rw [← span_singleton_eq_bot, ← IsLocalization.map_under M A (span {p.snd * E}), h,
      Ideal.map_bot]
  let 𝔪 : Modulus K := .ofIdeal _ h𝔣
  have hmem : span {c₀} ∈ integralIdealsPrimeTo 𝔪 := Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
      ⟨by simpa using hc₀, by simpa [𝔪] using isCoprime_iff_sup_eq.mp hcop⟩)
  -- A prime in the ray class of `(c₀)` has a generator `c ≡ c₀`.
  obtain ⟨v, hvT, hv, hvc⟩ := hT 𝔪 (by simp [𝔪]) (by simp [𝔪]) (idealClass 𝔪 ⟨_, hmem⟩)
  obtain ⟨c, hc, hcc₀, -⟩ := exists_span_eq_of_idealClass_eq hmem hvc
  obtain ⟨s, hs⟩ := mem_span_singleton'.mp
    (add_mem (show algebraMap (𝓞 K) A c - algebraMap (𝓞 K) A c₀ ∈ span {p.snd * E} by
      simpa [𝔪] using hcc₀) hc₀t)
  obtain ⟨b, hb⟩ := hqb
  obtain ⟨d, hd⟩ := hdvd
  refine ⟨t + s * E, c, v, hvT, ?_, hc.symm, d + s * b, ?_⟩
  · rw [MennickePair.shiftFst_fst]
    linear_combination hs
  · rw [MennickePair.shiftFst_fst]
    linear_combination hd + s * E * hb

end Denominator

section PowerReduction

variable {K : Type} [Field K] [NumberField K] {A : Type*} [CommRing A] [Algebra (𝓞 K) A]
  (M : Submonoid (𝓞 K)) [IsLocalization M A] {I : Ideal A}

include M in
/-- **Power reduction over an arithmetic ring.** Let `ℓ` be a prime number, let `K` contain the
`ℓ ^ (j + 1)`-th roots of unity, and let `(a, b)` be a pair of level `I`. Let `q ∈ I` divide `b` and
`a - 1`, and let `e ∈ 𝓞 K` be prime to `b` and not an `ℓ ^ (j + 1)`-th power in the ray class field
of the modulus with finite part the contraction of `(b e ^ (ℓ ^ k))` and no real place. Suppose
that `b` is an `ℓ ^ j`-th power times `q` modulo `a + t b` whenever `a + t b` is `≡ 1` modulo `q`
and generates a prime of `𝓞 K`. Then `[b/a]` is an `ℓ ^ k`-th power. -/
theorem exists_mennickeGroupOf_eq_pow_of_forall_pow_ne {ℓ j k : ℕ} (hℓ : ℓ.Prime)
    [HasEnoughRootsOfUnity (𝓞 K) (ℓ ^ (j + 1))] (p : MennickePair I) {q : A}
    (hq : q ∈ I) (hqb : q ∣ p.snd) (hqa : q ∣ p.fst - 1) {e : 𝓞 K}
    (hbe : IsCoprime p.snd (algebraMap (𝓞 K) A e))
    (he : ∀ 𝔪 : Modulus K, 𝔪.infinitePart = ∅ →
      𝔪.finitePart = (span {p.snd * algebraMap (𝓞 K) A e ^ ℓ ^ k}).under (𝓞 K) →
        ∀ x : 𝓞 (rayClassField 𝔪), x ^ ℓ ^ (j + 1) ≠ algebraMap (𝓞 K) _ e)
    (hc : ∀ (t : A) (c : 𝓞 K) (v : HeightOneSpectrum (𝓞 K)),
      (p.shiftFst t).fst = algebraMap (𝓞 K) A c → v.asIdeal = span {c} →
        q ∣ (p.shiftFst t).fst - 1 → ∃ x : A, (p.shiftFst t).fst ∣ p.snd - x ^ ℓ ^ j * q) :
    ∃ p' : MennickePair I, MennickeGroup.of p = MennickeGroup.of p' ^ ℓ ^ k := by
  have hs := MennickeGroup.isMennickeSymbol_of (I := I)
  by_cases hb : p.snd = 0
  · exact ⟨.one, by rw [hs.map_eq_one_of_snd_eq_zero hb, hs.map_one, one_pow]⟩
  obtain rfl | he0 := eq_or_ne e 0
  · have hu : IsUnit p.snd := isCoprime_zero_right.1 (by simpa using hbe)
    exact ⟨.one, by rw [hs.map_eq_one_of_dvd_snd_sub hu (by simp), hs.map_one, one_pow]⟩
  have := nontrivial_of_ne _ _ hb
  have := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (IsLocalization.le_nonZeroDivisors_of_nontrivial M A)
  have hinj := IsLocalization.injective A (IsLocalization.le_nonZeroDivisors_of_nontrivial M A)
  obtain ⟨t, c, v, hve, hr, hcv, hdvd⟩ := exists_shiftFst_fst_eq M p hb hqb hqa
    (pow_ne_zero (ℓ ^ k) ((map_ne_zero_iff _ hinj).mpr he0)) hbe.pow_right
    (T := {v | ∀ x : 𝓞 K, x ^ ℓ ^ (j + 1) - e ∉ v.asIdeal}) fun 𝔪 h h' g ↦ by
      obtain ⟨v, hv, hve⟩ :=
        (infinite_setOf_idealClass_eq_and_forall_pow_sub_notMem 𝔪 (he 𝔪 h h') g).nonempty
      exact ⟨v, hve, hv⟩
  obtain ⟨x, hx⟩ := hc t c v hr hcv (dvd_of_mul_right_dvd hdvd)
  rw [← hs.map_shiftFst p t]
  rw [← p.shiftFst_snd t] at hx
  generalize p.shiftFst t = r at hr hdvd hx
  by_cases hu : IsUnit (algebraMap (𝓞 K) A c)
  · exact ⟨.one, by rw [hs.map_eq_one_of_isUnit_fst (hr ▸ hu), hs.map_one, one_pow]⟩
  -- The residue field of `c` in `A` is that of `v`, in which `e` is not an `ℓ ^ (j + 1)`-th power.
  obtain ⟨hunder, hmax⟩ := under_span_eq_and_isMaximal M hcv hu
  rw [← hr] at hmax hunder
  have hr0 : span {r.fst} ≠ ⊥ := fun h ↦ v.ne_bot (by
    rw [← hunder, h]; exact comap_bot_of_injective _ hinj)
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  have := Ring.HasFiniteQuotients.finiteQuotient hr0
  have he' (x : A) : ¬ r.fst ∣ x ^ ℓ ^ (j + 1) - algebraMap (𝓞 K) A e := fun hx ↦ by
    obtain ⟨y, hy⟩ := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization
      A M hr0 (Ideal.Quotient.mk _ x)
    replace hy := (Ideal.Quotient.mk_algebraMap (𝓞 K) (span {r.fst}) y).trans hy
    refine hve y ?_
    rw [← hunder, mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_pow, map_pow,
      hy, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton.mpr hx
  obtain ⟨p', -, hp'⟩ := hs.exists_eq_pow_of_forall_not_dvd_pow_sub hℓ he' hq hdvd hx
  exact ⟨p', hp'⟩

end PowerReduction

end NumberField
