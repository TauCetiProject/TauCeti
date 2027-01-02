/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.LocalDepthOrder.Basic
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
public import TauCeti.RingTheory.MennickeSymbol.Basic
public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.LocalDepth
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.PowerReciprocity
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# The power residue symbol is a Mennicke symbol

Let `K` be a totally complex number field containing the `n`-th roots of unity, and let `I` be an
ideal of `𝓞 K`. A Mennicke pair `(a, b)` at level `I` has a power residue symbol `(b / a)_n`, read
at the principal ideal `(a)`. If `n` divides the local-depth order `r(I)`, this is a Mennicke
symbol, and for `I ≠ 0` it takes every `n`-th root of unity of `𝓞 K` as a value. For `n = r(I)` it
is the symbol by which Bass, Milnor and Serre compute the universal Mennicke group of level `I`.

The symbol `(b / a)_n` is multiplicative in `b` and depends only on `b` modulo `a`. That it depends
only on `a` modulo `b` is a consequence of reciprocity: `(b / a)_n` agrees with `(a / b)_n` up to
the norm-residue symbols `(a, b)_v` at the places `v` above `n`, the infinite places being complex.
The level is deep enough at each such `v` for `(a, b)_v` to depend only on `a` modulo `b`.

Surjectivity does not use the depth of the level: at any nonzero level `I` there is `a ≡ 1` modulo
`I` exactly divisible by a prime `P` not dividing `n I`, and `b ∈ I` can be chosen with a prescribed
residue modulo `P` and `b ≡ 1` modulo `a P⁻¹`, so that `(b / a)_n = (b / P)_n` is arbitrary.

## Main definitions

* `Ideal.MennickePair.powerResidueSymbol`: the symbol `(b / a)_n` of a Mennicke pair `(a, b)`, as
  an `n`-th root of unity of `𝓞 K`.

## Main results

* `Ideal.isMennickeSymbol_powerResidueSymbol`: it satisfies the Mennicke relations when `K` is
  totally complex and `n ∣ r(I)`.
* `Ideal.MennickePair.powerResidueSymbol_surjective`: at every nonzero level it is surjective onto
  the `n`-th roots of unity.
* `Ideal.MennickePair.rootsOfUnityPowOfDvd_powerResidueSymbol`: if `d ∣ n` and the norm of `a` is
  prime to `n / d`, for instance if `n ∣ r(I)`, the symbol `(b / a)_d` is the power of exponent
  `n / d` of `(b / a)_n`.
* `Ideal.MennickePair.powerResidueSymbol_ne_one`: at every nonzero level it is not trivial when
  `n ≠ 1`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), §3, Theorem 3.6 and its proof.
-/

public section

open IsDedekindDomain NumberField TauCeti.NumberField

namespace Ideal

section Symbol

variable {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)} {n : ℕ} [NeZero n]
  [HasEnoughRootsOfUnity (𝓞 K) n]

namespace MennickePair

variable (n) in
/-- **The power residue symbol of a Mennicke pair**: the `n`-th power residue symbol `(b / a)_n` of
the pair `(a, b)`, read at the principal ideal `(a)`. It is an `n`-th root of unity of `𝓞 K` because
`b` is invertible modulo `a`. -/
noncomputable def powerResidueSymbol (p : MennickePair I) : rootsOfUnity n (𝓞 K) :=
  rootsOfUnity.mkOfPowEq (powerResidueSymbolIdeal (span {p.fst}) n (Quotient.mk _ p.snd)) <|
    powerResidueSymbolIdeal_pow_eq_one <| Quotient.isUnit_mk_iff.2 <|
      isCoprime_iff_sup_eq.1 (isCoprime_span_singleton_iff _ _ |>.2 p.isCoprime.symm)

@[simp]
theorem coe_powerResidueSymbol (p : MennickePair I) :
    ((p.powerResidueSymbol n : (𝓞 K)ˣ) : 𝓞 K) =
      powerResidueSymbolIdeal (span {p.fst}) n (Quotient.mk _ p.snd) := by
  rw [powerResidueSymbol, rootsOfUnity.coe_mkOfPowEq]

/-- The power residue symbol of a pair depends only on its first entry `a` and on the class of its
second entry modulo `a`, not on the level. -/
theorem powerResidueSymbol_eq_of_dvd_sub {J : Ideal (𝓞 K)} {p : MennickePair I}
    {q : MennickePair J} (hfst : p.fst = q.fst) (h : p.fst ∣ p.snd - q.snd) :
    p.powerResidueSymbol n = q.powerResidueSymbol n := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_powerResidueSymbol, coe_powerResidueSymbol, ← hfst,
    Quotient.eq.2 (mem_span_singleton.2 h)]

/-- The power residue symbol `(b / a)_n` is trivial when `a` is a unit. -/
theorem powerResidueSymbol_eq_one_of_isUnit_fst {p : MennickePair I} (hp : IsUnit p.fst) :
    p.powerResidueSymbol n = 1 := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_powerResidueSymbol, span_singleton_eq_top.2 hp, powerResidueSymbolIdeal_top]
  simp

/-- The power residue symbol `(0 / a)_n` is trivial: `a` is then a unit. -/
theorem powerResidueSymbol_eq_one_of_snd_eq_zero {p : MennickePair I} (hp : p.snd = 0) :
    p.powerResidueSymbol n = 1 :=
  powerResidueSymbol_eq_one_of_isUnit_fst (isCoprime_zero_right.1 (hp ▸ p.isCoprime))

/-- The power residue symbol is multiplicative in the second entry. -/
@[simp]
theorem powerResidueSymbol_mulSnd (p q : MennickePair I) (h : p.fst = q.fst) :
    (p.mulSnd q h).powerResidueSymbol n = p.powerResidueSymbol n * q.powerResidueSymbol n := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_powerResidueSymbol, Subgroup.coe_mul, Units.val_mul, coe_powerResidueSymbol,
    coe_powerResidueSymbol, ← h, mulSnd_fst, mulSnd_snd, map_mul, map_mul]

/-- **Change of degree.** If `d ∣ n` and the norm of the first entry `a` is prime to `n / d`, then
`((b / a)_n) ^ (n / d) = (b / a)_d`. The condition on `a` holds if `n` divides the local-depth order
of the level, by `Ideal.MennickePair.coprime_absNorm_span_fst`. -/
theorem rootsOfUnityPowOfDvd_powerResidueSymbol {d : ℕ} [NeZero d] [HasEnoughRootsOfUnity (𝓞 K) d]
    (hd : d ∣ n) {p : MennickePair I} (hp : (absNorm (span {p.fst})).Coprime (n / d)) :
    TauCeti.rootsOfUnityPowOfDvd hd (p.powerResidueSymbol n) = p.powerResidueSymbol d := by
  refine Subtype.ext (Units.ext ?_)
  have hu : IsUnit (Quotient.mk (span {p.fst}) p.snd) := Quotient.isUnit_mk_span_singleton_iff.2
    p.isCoprime
  rw [TauCeti.coe_rootsOfUnityPowOfDvd_apply, Units.val_pow_eq_pow_val, coe_powerResidueSymbol,
    coe_powerResidueSymbol, ← powerResidueSymbolIdeal_pow_div hp hd, ← hu.unit_spec,
    MulChar.pow_apply_coe]

omit [NeZero n] [HasEnoughRootsOfUnity (𝓞 K) n] in
/-- If `n ∣ r(I)`, the norm of the first entry of a Mennicke pair at level `I` is prime to `n`. -/
theorem coprime_absNorm_span_fst (hn : n ∣ localDepthOrder K I) (p : MennickePair I) :
    (absNorm (span {p.fst})).Coprime n := by
  refine absNorm_coprime_of_isCoprime_span_natCast (isCoprime_iff_exists.2
    ⟨p.fst, mem_span_singleton_self _, 1 - p.fst, ?_, by ring⟩)
  exact span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast hn) <| le_span_localDepthOrder I <|
    sub_mem_comm_iff.1 p.fst_sub_one_mem

omit [HasEnoughRootsOfUnity (𝓞 K) n] in
/-- For a nonzero ideal `I` there are `a ≡ 1` modulo `I` and a prime `P` not dividing `n I` such
that `(a) = P C` with `P` not dividing `C`. -/
private theorem exists_span_singleton_eq_mul (hI : I ≠ ⊥) : ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ I ∧
    ∃ P : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∉ P.asIdeal ∧ IsCoprime P.asIdeal I ∧
      ∃ C, IsCoprime P.asIdeal C ∧ span {a} = P.asIdeal * C := by
  obtain ⟨P, hP⟩ := (Ideal.finite_factors (I := span {(n : 𝓞 K)} * I)
    (mul_ne_zero (by simpa using NeZero.ne n) hI)).infinite_compl.nonempty
  have hPn : (n : 𝓞 K) ∉ P.asIdeal := fun h ↦
    hP ((dvd_span_singleton.2 h).trans (dvd_mul_right _ _))
  have hPI : IsCoprime P.asIdeal I := isCoprime_iff_codisjoint.2 <|
    P.isMaximal.out.not_le_iff_codisjoint.1 fun h ↦
      hP ((dvd_iff_le.2 h).trans (dvd_mul_left _ _))
  obtain ⟨π, hπ, hπ2⟩ : ∃ π ∈ P.asIdeal, π ∉ P.asIdeal * P.asIdeal := by
    simpa [pow_two] using exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot P.isPrime.ne_top 1
  -- `a` is `1` modulo `I` and `π` modulo `P ^ 2`
  obtain ⟨a, ha0, haP, haI⟩ := (hPI.mul_left hPI).exists_ne_zero_mk_eq_and_mk_eq
    (mul_ne_zero (mul_ne_zero P.ne_bot P.ne_bot) hI) (Quotient.mk _ π) 1
  rw [Quotient.eq] at haP
  have ha : a ∈ P.asIdeal := by simpa using add_mem (mul_le_left haP) hπ
  obtain ⟨C, hC⟩ := dvd_span_singleton.2 ha
  refine ⟨a, ha0, Quotient.eq.1 (haI.trans (_root_.map_one _).symm), P, hPn, hPI, C,
    isCoprime_iff_codisjoint.2 (P.isMaximal.out.not_le_iff_codisjoint.1 fun h ↦ hπ2 ?_), hC⟩
  simpa using sub_mem (Ideal.mul_mono_right h (hC.le (mem_span_singleton_self a))) haP

/-- **The power residue symbol takes all values** at every nonzero level `I`: every `n`-th root of
unity of `𝓞 K` is `(b / a)_n` for some Mennicke pair `(a, b)` at level `I`. -/
theorem powerResidueSymbol_surjective (hI : I ≠ ⊥) :
    Function.Surjective (powerResidueSymbol (I := I) n) := by
  intro ζ
  obtain ⟨a, ha0, haI, P, hPn, hPI, C, hPC, haC⟩ := exists_span_singleton_eq_mul (n := n) hI
  have := P.isMaximal
  have hcop {x : 𝓞 K} (hx : x ∉ P.asIdeal) : IsCoprime P.asIdeal (span {x}) :=
    isCoprime_iff_codisjoint.2 <| P.isMaximal.out.not_le_iff_codisjoint.1 fun h ↦
      hx ((span_singleton_le_iff_mem _).1 h)
  have hPC0 : P.asIdeal * C ≠ ⊥ := by rwa [← haC, ne_eq, span_singleton_eq_bot]
  -- `b` lies in `I`, is `1` modulo `C`, and its residue modulo `P` has symbol `ζ`
  obtain ⟨x, hx⟩ := exists_powerResidueSymbol_eq (P := P.asIdeal)
    (absNorm_coprime_of_isCoprime_span_natCast (hcop hPn)) ((mem_rootsOfUnity' _ _).1 ζ.property)
  obtain ⟨b, -, hbP, hb⟩ := (hPC.mul_right hPI).exists_ne_zero_mk_eq_and_mk_eq
    (mul_ne_zero P.ne_bot (mul_ne_zero (right_ne_zero_of_mul hPC0) hI)) x
      (Quotient.mk _ (1 - a))
  rw [Quotient.eq] at hb
  have hbI : b ∈ I := by
    convert sub_mem (mul_le_right hb) haI using 1
    ring
  have hbC : b - 1 ∈ C := by
    have haC' : a ∈ C := mul_le_right (haC.le (mem_span_singleton_self a))
    convert sub_mem (mul_le_left hb) haC' using 1
    ring
  have hbP' : b ∉ P.asIdeal := fun h ↦ (ζ : (𝓞 K)ˣ).ne_zero <| by
    rw [← hx, ← hbP, Quotient.eq_zero_iff_mem.2 h, MulChar.map_zero]
  have hab : IsCoprime a b := by
    rw [← isCoprime_span_singleton_iff, haC]
    exact (hcop hbP').mul_left (isCoprime_iff_exists.2
      ⟨1 - b, by simpa using neg_mem hbC, b, mem_span_singleton_self b, by ring⟩)
  refine ⟨⟨a, b, haI, hbI, hab⟩, Subtype.ext (Units.ext ?_)⟩
  rw [coe_powerResidueSymbol, haC, powerResidueSymbolIdeal_mul_right P.ne_bot
    (right_ne_zero_of_mul hPC0), hbP, Quotient.eq.2 hbC, _root_.map_one (Quotient.mk C),
    MulChar.map_one, mul_one, powerResidueSymbolIdeal_of_isMaximal, hx]

/-- The power residue symbol of degree `n ≠ 1` is not trivial at a nonzero level. -/
theorem powerResidueSymbol_ne_one (hI : I ≠ ⊥) (hn : n ≠ 1) :
    powerResidueSymbol (I := I) n ≠ 1 := fun h ↦ hn <| by
  rw [← HasEnoughRootsOfUnity.natCard_rootsOfUnity (𝓞 K) n, Nat.card_eq_one_iff_exists]
  refine ⟨1, fun ζ ↦ ?_⟩
  obtain ⟨p, rfl⟩ := powerResidueSymbol_surjective hI ζ
  rw [h, Pi.one_apply]

end MennickePair

end Symbol

variable {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} {n : ℕ} [NeZero n]

namespace MennickePair

omit [NeZero n] in
/-- At a level `I` for which `n ≠ 1` divides `r(I)`, the first entry of a Mennicke pair is not
zero. -/
private theorem fst_ne_zero (hn : n ∣ localDepthOrder K I) (hn1 : n ≠ 1) (p : MennickePair I) :
    p.fst ≠ 0 := fun h ↦ hn1 <| by
  have hI : I = ⊤ := I.eq_top_iff_one.2 (by simpa [h] using p.fst_sub_one_mem)
  simpa [hI] using hn

omit [NeZero n] in
/-- If `n ∣ r(I)`, the first entry of a Mennicke pair at level `I` is a unit at the places
above `n`. -/
private theorem valuation_fst_eq_one (hn : n ∣ localDepthOrder K I) (p : MennickePair I)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (n : 𝓞 K) ∈ v.asIdeal) :
    v.valuation K (p.fst : K) = 1 := by
  have := v.isPrime
  have hIv : I ≤ v.asIdeal := (le_span_localDepthOrder I).trans <|
    (span_singleton_le_iff_mem _).2 (v.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hn) hv)
  rw [v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
  exact fun h ↦ v.isPrime.one_notMem (by simpa using sub_mem h (hIv p.fst_sub_one_mem))

variable [HasEnoughRootsOfUnity K n] [IsTotallyComplex K]

/-- **Dependence on the first entry.** The symbols of two Mennicke pairs `(a, b)` and `(a', b)` with
`a ≡ a'` modulo `b` agree: for `b ≠ 0`, by reciprocity both `(b / a)_n` and `(b / a')_n` are
`(a / b)_n` up to the same norm-residue symbols. -/
private theorem powerResidueSymbol_eq_of_dvd_fst_sub (hn : n ∣ localDepthOrder K I)
    {p q : MennickePair I} (hpq : p.snd = q.snd) (h : p.snd ∣ p.fst - q.fst) :
    p.powerResidueSymbol n = q.powerResidueSymbol n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Subsingleton.elim _ _
  rcases eq_or_ne p.snd 0 with hb | hb
  · rw [powerResidueSymbol_eq_one_of_snd_eq_zero hb,
      powerResidueSymbol_eq_one_of_snd_eq_zero (hpq ▸ hb)]
  have hp := RingOfIntegers.powerResidueSymbolIdeal_mul_inv_eq (n := n) (fst_ne_zero hn hn1 p) hb
    p.isCoprime
  have hq := RingOfIntegers.powerResidueSymbolIdeal_mul_inv_eq (n := n) (fst_ne_zero hn hn1 q) hb
    (hpq ▸ q.isCoprime)
  -- `(a / b)_n = (a' / b)_n` is not zero
  rw [← Quotient.eq.2 (mem_span_singleton.2 h)] at hq
  have h0 : algebraMap (𝓞 K) K
      (powerResidueSymbolIdeal (span {p.snd}) n (Quotient.mk _ p.fst)) ≠ 0 := by
    rw [map_ne_zero_iff _ RingOfIntegers.coe_injective, ne_eq,
      powerResidueSymbolIdeal_mk_eq_zero_iff, not_not]
    exact (isCoprime_span_singleton_iff _ _).2 p.isCoprime
  refine Subtype.ext (Units.ext (RingOfIntegers.coe_injective (inv_injective
    (mul_left_cancel₀ h0 ?_))))
  rw [coe_powerResidueSymbol, coe_powerResidueSymbol, ← hpq, hp, hq]
  simp only [InfinitePlace.normResidueSymbol_eq_one_of_isComplex _ (IsTotallyComplex.isComplex _)]
  congr 4
  refine funext fun v ↦ finprod_congr fun hv ↦
    v.normResidueSymbolAtFinitePlace_eq_of_valuation_sub_le hn p.snd_mem rfl
      (p.valuation_fst_eq_one hn hv) (q.valuation_fst_eq_one hn hv) ?_
  obtain ⟨t, ht⟩ := h
  rw [Units.val_mk0, Units.val_mk0, ← map_sub, ht, map_mul, map_mul]
  exact mul_le_of_le_one_right' (v.valuation_le_one t)

end MennickePair

variable [HasEnoughRootsOfUnity K n] [IsTotallyComplex K]

/-- **The power residue symbol is a Mennicke symbol.** Let `K` be a totally complex number field
containing the `n`-th roots of unity, and let `I` be an ideal of `𝓞 K` whose local-depth order is
divisible by `n`. Then `(a, b) ↦ (b / a)_n` satisfies the Mennicke relations at level `I`. -/
theorem isMennickeSymbol_powerResidueSymbol (hn : n ∣ localDepthOrder K I) :
    IsMennickeSymbol (MennickePair.powerResidueSymbol (I := I) n) where
  map_shiftSnd p t ht := MennickePair.powerResidueSymbol_eq_of_dvd_sub
    (p.shiftSnd_fst t ht) (by simp)
  map_mulSnd p q h := p.powerResidueSymbol_mulSnd q h
  map_shiftFst p t :=
    MennickePair.powerResidueSymbol_eq_of_dvd_fst_sub hn (p.shiftFst_snd t) (by simp)

end Ideal
