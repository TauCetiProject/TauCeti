/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Equiv
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.Chebotarev.Density.NormCongruence
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimesInProgressions
import TauCeti.NumberTheory.NumberField.Ideal.RootsOfUnity
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The exponent of the universal Mennicke group of an arithmetic ring

Let `K` be a number field and `A` a localization of `𝓞 K`, for instance a ring of `S`-integers, and
let `I` be an ideal of `A`. This file shows that the universal Mennicke group `C_I` is killed by the
number `m` of roots of unity in `K`, and hence so is `SK₁(A, I)`.

The proof is that of Bass, Milnor and Serre. Let `q` be such that `K` has no primitive `q`-th root
of unity. Every symbol of level `I ≠ 0` can be written `[b/c]` with `c ∈ 𝓞 K` generating a product
`𝔭₁ 𝔭₂` of two distinct primes of norm `≢ 1 (mod q)`: descend to the level `q I`, so that the
denominator is `≡ 1 (mod q)`; choose `𝔭₁` by Chebotarev's theorem in `K(μ_q)`, and `𝔭₂` by
Dirichlet's theorem so that `𝔭₁ 𝔭₂` has a totally positive generator congruent to the denominator.
The norm of `c` is then `≡ 1 (mod q)`, so `N 𝔭₂ ≢ 1` follows from `N 𝔭₁ ≢ 1`. The order of `[b/c]`
divides the exponent `lcm (N 𝔭₁ - 1, N 𝔭₂ - 1)` of `(𝓞 K ⧸ 𝔭₁ 𝔭₂)ˣ`, which for a prime power
`q` is not divisible by `q`.

## Main results

* `NumberField.exists_mennickePair_fst_span_eq_mul`: the two-prime denominator theorem.
* `NumberField.orderOf_mennickeGroup_of_dvd_exponent`: the order of `[b/c]`, for `c ∈ 𝓞 K`,
  divides the exponent of `(𝓞 K ⧸ c)ˣ`.
* `NumberField.orderOf_mennickeGroup_dvd_torsionOrder`: every element of `C_I` has order dividing
  the number of roots of unity in `K`.
* `NumberField.specialIdealAlgebraicK1_pow_torsionOrder_eq_one`: `SK₁(A, I)` is killed by the number
  of roots of unity in `K`.
* `NumberField.pow_torsionOrder_mem_commutator`: for `n ≥ 3`, the `m`-th power of a matrix of
  `SLₙ(A, I)` lies in `⁅Eₙ(A), SLₙ(A, I)⁆`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Theorem 3.2 and its
  corollaries, pp. 72–74.
-/

public section

open Ideal IsDedekindDomain NumberField.Units TauCeti
open Matrix (SpecialLinearGroup)

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [CommRing A] [Algebra (𝓞 K) A]
  (M : Submonoid (𝓞 K)) [IsLocalization M A] {I : Ideal A}

include M in
/-- A nontrivial localization of `𝓞 K` is a Dedekind domain containing `𝓞 K`: it inverts only
nonzero elements. -/
private theorem isDedekindDomain_of_isLocalization [Nontrivial A] :
    IsDedekindDomain A ∧ Function.Injective (algebraMap (𝓞 K) A) :=
  have hM : M ≤ nonZeroDivisors (𝓞 K) := le_nonZeroDivisors_of_noZeroDivisors fun h ↦
    not_isUnit_zero (M₀ := A) (map_zero (algebraMap (𝓞 K) A) ▸ IsLocalization.map_units A ⟨0, h⟩)
  have := IsLocalization.isDomain_of_le_nonZeroDivisors A hM
  ⟨IsLocalization.isDedekindDomain (𝓞 K) hM A, IsLocalization.injective A hM⟩

include M in
/-- **Lifting a denominator to `𝓞 K`.** Let `a ≡ 1` and `b ≡ 0` modulo `q ≠ 0` be coprime in `A`,
with `b ≠ 0`. There are a totally positive `a' ∈ 𝓞 K` and a nonzero ideal `𝔣` of `𝓞 K` prime to `a'`
such that `a' ≡ 1 (mod q)`, `a' ≡ a (mod b)`, and `𝔣` is contained in both `(q)` and `(b)`. -/
private theorem exists_isTotallyPositive_sub_mem_span {q : ℕ} (hq : q ≠ 0) {a b : A}
    (hab : IsCoprime a b) (hb0 : b ≠ 0) (ha : a - 1 ∈ span {(q : A)}) (hb : b ∈ span {(q : A)}) :
    ∃ (𝔣 : Ideal (𝓞 K)) (a' : 𝓞 K), 𝔣 ≠ ⊥ ∧ 𝔣 ≤ span {(q : 𝓞 K)} ∧
      𝔣 ≤ (span {b}).under (𝓞 K) ∧ a' ≠ 0 ∧ IsTotallyPositive (a' : K) ∧
      IsCoprime (span {a'}) 𝔣 ∧ a' - 1 ∈ span {(q : 𝓞 K)} ∧
      algebraMap (𝓞 K) A a' - a ∈ span {b} := by
  have hrep {c : A} (hc : c ≠ 0) (x : A) : ∃ y : 𝓞 K, algebraMap (𝓞 K) A y - x ∈ span {c} := by
    obtain ⟨y, hy⟩ := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization A M
      (I := span {c}) (by simpa using hc) (Ideal.Quotient.mk _ x)
    exact ⟨y, Ideal.Quotient.eq.mp hy⟩
  obtain ⟨d, hd⟩ := mem_span_singleton'.mp ha
  obtain ⟨b', rfl⟩ := mem_span_singleton'.mp hb
  -- Write `a = 1 + d q` and lift `d` modulo `b / q`.
  obtain ⟨d', hd'⟩ := hrep (left_ne_zero_of_mul hb0) d
  have h𝔟 : (span {b' * (q : A)}).under (𝓞 K) ≠ ⊥ := fun h ↦ hb0 <| by
    rw [← span_singleton_eq_bot, ← IsLocalization.map_under M A (span {b' * (q : A)}), h,
      Ideal.map_bot]
  have hq𝔣 : span {(q : 𝓞 K)} ≠ ⊥ := by simpa using hq
  obtain ⟨a', ha'0, ha', hpos⟩ :=
    exists_isTotallyPositive_sub_mem (mul_ne_zero h𝔟 hq𝔣) (1 + d' * q)
  have ha'q : a' - 1 ∈ span {(q : 𝓞 K)} := by
    have h := add_mem (mul_le_right ha') (mul_mem_left _ d' (mem_span_singleton_self (q : 𝓞 K)))
    convert h using 1
    ring
  have ha'b : algebraMap (𝓞 K) A a' - a ∈ span {b' * (q : A)} := by
    obtain ⟨t, ht⟩ := mem_span_singleton'.mp hd'
    have h := add_mem (mem_comap.mp (mul_le_left ha'))
      (mul_mem_left _ t (mem_span_singleton_self (b' * (q : A))))
    convert h using 1
    simp only [map_sub, map_add, map_one, map_mul, map_natCast]
    linear_combination hd - (q : A) * ht
  refine ⟨_, a', mul_ne_zero h𝔟 hq𝔣, mul_le_right, mul_le_left, ha'0, hpos,
    IsCoprime.mul_right ?_ ?_, ha'q, ha'b⟩
  · -- An inverse of `a` modulo `b` is represented in `𝓞 K`.
    obtain ⟨u, w, huw⟩ := hab
    obtain ⟨y, hy⟩ := hrep hb0 u
    obtain ⟨r, hr⟩ := mem_span_singleton'.mp ha'b
    obtain ⟨s, hs⟩ := mem_span_singleton'.mp hy
    refine isCoprime_iff_exists.mpr ⟨a' * y, mul_mem_right _ _ (mem_span_singleton_self a'),
      1 - a' * y, mem_comap.mpr (mem_span_singleton'.mpr
        ⟨w - r * algebraMap (𝓞 K) A y - a * s, ?_⟩), by ring⟩
    rw [map_sub, map_mul, map_one]
    linear_combination huw - algebraMap (𝓞 K) A y * hr - a * hs
  · exact (isCoprime_iff_exists.mpr ⟨a', mem_span_singleton_self a', 1 - a',
      neg_sub a' 1 ▸ neg_mem ha'q, by ring⟩)

include M in
/-- **The two-prime denominator theorem.** Let `A` be a localization of `𝓞 K`, let `I` be a nonzero
ideal of `A`, and suppose that `K` contains no primitive `q`-th root of unity. Every Mennicke symbol
of level `I` has the form `[b/c]` with `c ∈ 𝓞 K` generating a product of two distinct primes of
`𝓞 K` of norm `≢ 1 (mod q)`, which can be chosen outside any finite set `T`. -/
theorem exists_mennickePair_fst_span_eq_mul (hI : I ≠ ⊥) {q : ℕ}
    (hq : ¬ ∃ ζ : K, IsPrimitiveRoot ζ q) {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite)
    (p : MennickePair I) :
    ∃ (p' : MennickePair I) (c : 𝓞 K) (v w : HeightOneSpectrum (𝓞 K)),
      MennickeGroup.of p' = MennickeGroup.of p ∧ p'.fst = algebraMap (𝓞 K) A c ∧
      span {c} = v.asIdeal * w.asIdeal ∧ v ≠ w ∧ v ∉ T ∧ w ∉ T ∧
      (absNorm v.asIdeal : ZMod q) ≠ 1 ∧ (absNorm w.asIdeal : ZMod q) ≠ 1 := by
  have : Nontrivial A := (Submodule.nontrivial_iff A).mp ⟨I, ⊥, hI⟩
  obtain ⟨_, hinj⟩ := isDedekindDomain_of_isLocalization (A := A) M
  have hq0 : q ≠ 0 := by rintro rfl; exact hq ⟨0, .zero⟩
  -- Descend to the level `J = q I`, with nonzero second entry.
  let J : Ideal A := I * span {(q : A)}
  have hqA : (q : A) ≠ 0 := by
    rw [← map_natCast (algebraMap (𝓞 K) A), map_ne_zero_iff _ hinj]
    exact_mod_cast hq0
  have hJ : J ≠ ⊥ := mul_ne_zero hI (by simpa using hqA)
  obtain ⟨x, hx⟩ := MennickeGroup.ofLE_surjective mul_le_left hJ (MennickeGroup.of p)
  obtain ⟨r, hr0, rfl⟩ := MennickeGroup.exists_snd_ne_zero hJ x
  obtain ⟨𝔣, a, h𝔣, h𝔣q, h𝔣b, ha0, hapos, hacop, haq, hab⟩ :=
    exists_isTotallyPositive_sub_mem_span (K := K) M hq0 r.isCoprime hr0
      (mul_le_right r.fst_sub_one_mem) (mul_le_right r.snd_mem)
  -- The first prime has norm `≢ 1`, and the second makes the product principal, in the progression.
  have hfin : {v : HeightOneSpectrum (𝓞 K) | 𝔣 ≤ v.asIdeal}.Finite :=
    Set.finite_coe_iff.mp (finite_heightOneSpectrum_le h𝔣)
  obtain ⟨v, ⟨hvq, hvT⟩, hv𝔣⟩ :=
    (((Chebotarev.infinite_setOf_natCast_absNorm_ne_one K hq).sdiff hT).sdiff hfin).nonempty
  have hvcop : IsCoprime v.asIdeal 𝔣 := isCoprime_iff_sup_eq.mpr
    (v.isMaximal.out.2 _ (left_lt_sup.mpr hv𝔣))
  obtain ⟨w, ⟨c, hca, hcpos, hc⟩, hw⟩ :=
    ((infinite_setOf_span_eq_mul_asIdeal h𝔣 ha0 hacop v.ne_bot hvcop).sdiff
      (hT.insert v)).nonempty
  rw [Set.mem_insert_iff, not_or] at hw
  obtain ⟨t, ht⟩ := mem_span_singleton'.mp
    (by simpa using add_mem (mem_comap.mp (h𝔣b hca)) hab :
      algebraMap (𝓞 K) A c - r.fst ∈ span {r.snd})
  refine ⟨⟨(r.shiftFst t).fst, _, mul_le_left (r.shiftFst t).fst_sub_one_mem,
    mul_le_left (r.shiftFst t).snd_mem, (r.shiftFst t).isCoprime⟩, c, v, w, ?_, ?_, hc,
    Ne.symm hw.1, hvT, hw.2, hvq, fun hwq ↦ hvq ?_⟩
  · rw [← MennickeGroup.ofLE_of mul_le_left (r.shiftFst t),
      MennickeGroup.isMennickeSymbol_of.map_shiftFst, hx]
  · rw [MennickePair.shiftFst_fst, ht]
    ring
  · -- `c` is totally positive and `≡ 1`, so `N 𝔭₁ N 𝔭₂ = N (c) ≡ 1`.
    have hcpos' : IsTotallyPositive (c : K) := by
      simpa [ha0] using hapos.inv.mul hcpos
    have hN : 0 ≤ Algebra.norm ℤ c := by
      exact_mod_cast Algebra.coe_norm_int c ▸ norm_nonneg_of_isTotallyPositive hcpos'
    have h := natCast_absNorm_span_singleton_eq_of_sub_mem (m := q) (a := c) (b := 1)
      (by simpa using hN) (by simpa using add_mem (h𝔣q hca) haq)
    simpa [hc, hwq] using h

include M in
/-- **The order of a symbol.** The order of a Mennicke symbol `[b/c]` with `c ∈ 𝓞 K`, over a
localization of `𝓞 K`, divides the exponent of `(𝓞 K ⧸ c)ˣ`. -/
theorem orderOf_mennickeGroup_of_dvd_exponent {p : MennickePair I} {c : 𝓞 K}
    (hpc : p.fst = algebraMap (𝓞 K) A c) :
    orderOf (MennickeGroup.of p) ∣ Monoid.exponent (𝓞 K ⧸ span {c})ˣ := by
  have hs := MennickeGroup.isMennickeSymbol_of (I := I)
  obtain ⟨s, t, hst⟩ := p.isCoprime
  by_cases hp0 : p.fst = 0
  · -- The second entry is then a unit, and the symbol is trivial.
    have hu : IsUnit p.snd := .of_mul_eq_one t (by linear_combination hst - s * hp0)
    rw [hs.map_eq_one_of_dvd_snd_sub hu (by simp), orderOf_one]
    exact one_dvd _
  have hc0 : span {c} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    rintro rfl
    exact hp0 (hpc.trans (map_zero _))
  -- The second entry of `p` is the image of a unit of the finite ring `𝓞 K ⧸ c`.
  let f := quotientMap (I := span {c}) (span {p.fst}) (algebraMap (𝓞 K) A) (by
    rw [span_singleton_le_iff_mem, mem_comap, hpc]
    exact mem_span_singleton_self _)
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨y, rfl⟩ := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization
      A M (by simpa using hp0) x
    exact ⟨Ideal.Quotient.mk _ y, quotientMap_mk⟩
  have : Finite (𝓞 K ⧸ span {c}) := Ring.HasFiniteQuotients.finiteQuotient hc0
  have hb : Ideal.Quotient.mk (span {p.fst}) p.snd * Ideal.Quotient.mk _ t = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_span_singleton']
    exact ⟨-s, by linear_combination -hst⟩
  obtain ⟨u, hu⟩ := f.surjective_units_map_of_surjective hf (Units.mkOfMulEqOne _ _ hb)
  refine orderOf_dvd_of_pow_eq_one (hs.pow_eq_one_of_dvd_snd_pow_sub_one ?_)
  have h := congrArg Units.val (congrArg (Units.map f.toMonoidHom)
    (Monoid.pow_exponent_eq_one u))
  rw [map_pow, hu, map_one, Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Units.val_one,
    ← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h
  exact mem_span_singleton.mp h

include M in
/-- If `K` contains no primitive `ℓ ^ k`-th root of unity, then `ℓ ^ k` divides the order of no
element of the universal Mennicke group of a localization of `𝓞 K`. -/
private theorem not_pow_dvd_orderOf_mennickeGroup {ℓ k : ℕ} (hℓ : ℓ.Prime)
    (hk : ¬ ∃ ζ : K, IsPrimitiveRoot ζ (ℓ ^ k)) (x : MennickeGroup I) : ¬ ℓ ^ k ∣ orderOf x := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [Subsingleton.elim x 1, orderOf_one, Nat.dvd_one]
    exact fun h ↦ hk ⟨1, h ▸ IsPrimitiveRoot.one⟩
  have : Nontrivial A := (Submodule.nontrivial_iff A).mp ⟨I, ⊥, hI⟩
  obtain ⟨_, -⟩ := isDedekindDomain_of_isLocalization (A := A) M
  obtain ⟨p, rfl⟩ := MennickeGroup.of_surjective x
  obtain ⟨p', c, v, w, hp, hpc, hc, hvw, -, -, hv, hw⟩ :=
    exists_mennickePair_fst_span_eq_mul M hI hk Set.finite_empty p
  have hnd {P : HeightOneSpectrum (𝓞 K)} (h : (absNorm P.asIdeal : ZMod (ℓ ^ k)) ≠ 1) :
      ¬ ℓ ^ k ∣ absNorm P.asIdeal - 1 := fun hP ↦ h <| by
    have hpos : 1 ≤ absNorm P.asIdeal :=
      Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero_of_nonZeroDivisors
        ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)
    exact_mod_cast ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.modEq_iff_dvd' hpos).mpr hP)).symm
  intro hdvd
  have := v.isMaximal
  have := w.isMaximal
  replace hdvd := (hdvd.trans (hp ▸ orderOf_mennickeGroup_of_dvd_exponent M hpc)).trans
    (hc ▸ Monoid.exponent_dvd_of_forall_pow_eq_one
      (pow_lcm_absNorm_sub_one_eq_one fun h ↦ hvw (HeightOneSpectrum.ext h)))
  -- A prime power dividing the least common multiple divides one of `N 𝔭₁ - 1` and `N 𝔭₂ - 1`.
  have hv0 := absNorm_sub_one_ne_zero v.asIdeal
  have hw0 := absNorm_sub_one_ne_zero w.asIdeal
  rw [hℓ.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hv0 hw0), Nat.factorization_lcm hv0 hw0,
    Finsupp.sup_apply, le_sup_iff, ← hℓ.pow_dvd_iff_le_factorization hv0,
    ← hℓ.pow_dvd_iff_le_factorization hw0] at hdvd
  exact hdvd.elim (hnd hv) (hnd hw)

include M in
/-- **The exponent of the universal Mennicke group of an arithmetic ring.** Let `A` be a
localization of the ring of integers of a number field `K`, such as a ring of `S`-integers. Every
element of the universal Mennicke group `C_I` of an ideal `I` of `A` has order dividing the number
of roots of unity in `K`. -/
theorem orderOf_mennickeGroup_dvd_torsionOrder (x : MennickeGroup I) :
    orderOf x ∣ torsionOrder K := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun ℓ k hℓ hdvd ↦ ?_
  by_contra h
  refine not_pow_dvd_orderOf_mennickeGroup M hℓ (fun ⟨ζ, hζ⟩ ↦ h ?_) x hdvd
  have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
  exact dvd_torsionOrder_of_isPrimitiveRoot hζ

include M in
/-- **`SK₁(A, I)` is killed by the number of roots of unity in `K`**, for an ideal `I` of a
localization `A` of `𝓞 K`. -/
theorem specialIdealAlgebraicK1_pow_torsionOrder_eq_one (x : specialIdealAlgebraicK1 I.toTwoSided) :
    x ^ torsionOrder K = 1 := by
  have : Ring.DimensionLEOne A := by
    rcases subsingleton_or_nontrivial A with _ | _
    · exact ⟨fun _ hp ↦ (hp.ne_top (Subsingleton.elim _ _)).elim⟩
    · exact (isDedekindDomain_of_isLocalization (A := A) M).1.toDimensionLEOne
  obtain ⟨y, rfl⟩ := specialIdealAlgebraicK1.ofMennickeGroup_surjective
    (hasStableRangeLE_two_of_dimensionLEOne A) x
  rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (orderOf_mennickeGroup_dvd_torsionOrder M y),
    map_one]

include M in
/-- **Powers of congruence matrices are products of commutators.** Let `I` be an ideal of a
localization `A` of `𝓞 K` and `n ≥ 3`. If `K` has `m` roots of unity, then the `m`-th power of every
`g ∈ SLₙ(A, I)` lies in the commutator subgroup `⁅Eₙ(A), SLₙ(A, I)⁆`. -/
theorem pow_torsionOrder_mem_commutator {n : ℕ} (hn : 3 ≤ n)
    {g : SpecialLinearGroup (Fin n) A}
    (hg : g ∈ (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker) :
    g ^ torsionOrder K ∈ ⁅(elementarySubgroup (Fin n) A).comap SpecialLinearGroup.toGL,
      (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker⁆ := by
  rcases subsingleton_or_nontrivial A with _ | _
  · rw [show g ^ torsionOrder K = 1 from
      SpecialLinearGroup.ext _ _ fun _ _ ↦ Subsingleton.elim _ _]
    exact one_mem _
  obtain ⟨_, -⟩ := isDedekindDomain_of_isLocalization (A := A) M
  have h := specialIdealAlgebraicK1_pow_torsionOrder_eq_one M
    (specialIdealAlgebraicK1.mkSL n I ⟨g, hg⟩)
  rw [← map_pow] at h
  exact (specialIdealAlgebraicK1.mkSL_eq_one_iff_mem_commutator hn).mp h

end NumberField
