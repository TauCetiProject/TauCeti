/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Safe places of a CM field

Let `E` be a CM field, `K₀ ⊆ E` a CM subfield (an imaginary quadratic field in the applications),
`𝔑` an ideal of `𝓞 E` and `β₀ ∈ 𝓞 K₀`. A finite place `w` of `E` is **safe** for `𝔑` and `β₀`
(`TauCeti.IsSafePlace`) if the place `u` of `K₀` below `w` contains `β₀ - b` for some `b ∈ ℤ` with
`β₀ - b` coprime to its conjugate, `𝔑 ⊄ w`, and `𝔑` lies in no place above `conj u`.

Since `β₀ - b` and its conjugate are coprime, they do not both lie in `u`, so `u ≠ conj u`. Hence
a safe place `w` is split, `conj w ≠ w`, and `𝔑 ⊄ conj w` as `conj w` lies over `conj u`. These
are the places at which the Hecke elements `τ_{w,j}` (`TauCeti.tauHecke`) are formed.

Let `β₀ + conj β₀ = 1`, and let `d ∈ ℤ` be divisible by `β₀ - conj β₀`, as when
`(β₀ - conj β₀) ^ 2 = -d` (for `β₀ = (1 + √-d) / 2`). Then every finite place of `E` of prime
absolute norm not containing `d` satisfies the first condition: modulo such a place `β₀` is
congruent to an integer multiple `c d` of `d`, and `β₀ - c d` is coprime to its conjugate. Such a
`d ≠ 0` always exists, so if moreover `𝔑 ≠ ⊥`, all but finitely many finite places of prime
absolute norm are safe.

## Main definitions

* `TauCeti.IsSafePlace`: safe places.

## Main results

* `TauCeti.IsSafePlace.conjPlace_under_ne`: the place of `K₀` below a safe place is split.
* `TauCeti.IsSafePlace.conjPlace_ne`, `TauCeti.IsSafePlace.not_le_conjPlace`: a safe place is
  split, and `𝔑 ⊄ conj w`.
* `TauCeti.isCoprime_sub_intCast_mul_ringOfIntegersComplexConj`: `β₀ - c d` is coprime to its
  conjugate.
* `TauCeti.exists_sub_intCast_mem_of_prime_absNorm`, `TauCeti.IsSafePlace.of_prime_absNorm`: a
  place of prime norm not containing `d` lies over a place split prime to the discriminant.
* `TauCeti.finite_prime_absNorm_and_not_isSafePlace`: all but finitely many places of prime norm
  are safe.

## Attribution

Adapted from `New.Variety.IsSafe`, `New.Variety.SafePlace` and `New.GaloisRep.IsSplitPrimeToDisc`
in `src/Lib/Shimura/HeckeTower/HeckeData.lean` of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).

`TauCeti.isCoprime_sub_intCast_mul_ringOfIntegersComplexConj` and
`TauCeti.exists_sub_intCast_mem_of_prime_absNorm` are adapted and generalized from
`New.GaloisRep.isSplitPrimeToDisc_below_of_prime_norm`, and
`TauCeti.finite_prime_absNorm_and_not_isSafePlace` follows its combination with
`New.GaloisRep.isSafe_of_notMem_image_below` in the proof of
`New.GaloisRep.exists_padicRep_of_cuspidal_type_at_embedding`. All three are in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/GaloisRep/Main/SeedRepresentation.lean`
  (`New.GaloisRep.isSplitPrimeToDisc_below_of_prime_norm`,
  `New.GaloisRep.isSafe_of_notMem_image_below`).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

namespace TauCeti

/-- A finite place `w` of `E` is **safe** for an ideal `𝔑` of `𝓞 E` and `β₀ ∈ 𝓞 K₀` if the
place `u` of `K₀` below `w` contains `β₀ - b` for some `b ∈ ℤ` with `β₀ - b` coprime to its
conjugate, `𝔑 ⊄ w`, and `𝔑` lies in no place of `E` above `conj u`. -/
structure IsSafePlace [IsCMField K₀] (β₀ : 𝓞 K₀) (𝔑 : Ideal (𝓞 E))
    (w : HeightOneSpectrum (𝓞 E)) : Prop where
  exists_sub_intCast_mem : ∃ b : ℤ, β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal ∧
    IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b))
  not_le : ¬ 𝔑 ≤ w.asIdeal
  not_le_of_under_eq : ∀ v : HeightOneSpectrum (𝓞 E),
    v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal

namespace IsSafePlace

variable [IsCMField K₀] {β₀ : 𝓞 K₀} {𝔑 : Ideal (𝓞 E)} {w : HeightOneSpectrum (𝓞 E)}

omit [NumberField E] [IsCMField E] in
/-- The place of `K₀` below a safe place is split. -/
theorem conjPlace_under_ne (hs : IsSafePlace β₀ 𝔑 w) :
    (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀) := by
  obtain ⟨b, hb, hcop⟩ := hs.exists_sub_intCast_mem
  intro h
  -- `β₀ - b` and its conjugate are coprime, but both lie in the prime `u = conj u`
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop hb
    (((w.under (𝓞 K₀)).ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq h _).2 hb)

/-- A safe place is split: `conj w ≠ w`. -/
theorem conjPlace_ne (hs : IsSafePlace β₀ 𝔑 w) : w.conjPlace ≠ w :=
  conjPlace_ne_of_liesOver (u := w.under (𝓞 K₀)) hs.conjPlace_under_ne

/-- At a safe place `w`, the ideal `𝔑` is not contained in `conj w`, which lies over the
conjugate of the place below `w`. -/
theorem not_le_conjPlace (hs : IsSafePlace β₀ 𝔑 w) : ¬ 𝔑 ≤ w.conjPlace.asIdeal :=
  hs.not_le_of_under_eq _ (under_eq_iff_liesOver.2 inferInstance)

end IsSafePlace

/-- **Coprimality with the conjugate.** Let `β₀ ∈ 𝓞 K₀` with `β₀ + conj β₀ = 1`, and let `d ∈ ℤ`
be divisible by `β₀ - conj β₀`, such as `d` with `(β₀ - conj β₀) ^ 2 = -d` (for instance
`β₀ = (1 + √-d) / 2` with `d ≡ 3 mod 4`). Then for every `c ∈ ℤ` the element `β₀ - c d` is
coprime to its conjugate. -/
theorem isCoprime_sub_intCast_mul_ringOfIntegersComplexConj [IsCMField K₀] {β₀ : 𝓞 K₀} {d : ℤ}
    (hβ : β₀ + ringOfIntegersComplexConj K₀ β₀ = 1)
    (hdvd : β₀ - ringOfIntegersComplexConj K₀ β₀ ∣ (d : 𝓞 K₀)) (c : ℤ) :
    IsCoprime (β₀ - (c * d : ℤ)) (ringOfIntegersComplexConj K₀ (β₀ - (c * d : ℤ))) := by
  obtain ⟨t, ht⟩ := hdvd
  -- With `x = β₀ - c d` and `d = (x - conj x) t`: `(x + conj x) + 2ct (x - conj x) = 1`.
  refine ⟨1 + 2 * c * t, 1 - 2 * c * t, ?_⟩
  rw [map_sub, map_intCast]
  push_cast
  linear_combination hβ - 2 * (c : 𝓞 K₀) * ht

omit [IsCMField E] in
/-- **Places of prime norm lie over places split prime to the discriminant.** Let `β₀ ∈ 𝓞 K₀`
with `β₀ + conj β₀ = 1`, and let `d ∈ ℤ` be divisible by `β₀ - conj β₀`. If a finite place `w`
of `E` has prime absolute norm and `d ∉ w`, the place `u` of `K₀` below `w` contains `β₀ - b`
for some `b ∈ ℤ` with `β₀ - b` coprime to its conjugate: this is
`TauCeti.IsSafePlace.exists_sub_intCast_mem`. -/
theorem exists_sub_intCast_mem_of_prime_absNorm [IsCMField K₀] {β₀ : 𝓞 K₀} {d : ℤ}
    (hβ : β₀ + ringOfIntegersComplexConj K₀ β₀ = 1)
    (hdvd : β₀ - ringOfIntegersComplexConj K₀ β₀ ∣ (d : 𝓞 K₀)) {w : HeightOneSpectrum (𝓞 E)}
    (hq : (Ideal.absNorm w.asIdeal).Prime) (hd : (d : 𝓞 E) ∉ w.asIdeal) :
    ∃ b : ℤ, β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal ∧
      IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b)) := by
  -- Modulo `w`, `β₀ ≡ c d` for some `c ∈ ℤ`, as `w` has prime norm and `d ∉ w`.
  obtain ⟨c, hc⟩ := Ideal.exists_sub_intCast_mul_mem_of_prime_absNorm hq hd
    (algebraMap (𝓞 K₀) (𝓞 E) β₀)
  refine ⟨c * d, Ideal.mem_comap.mpr ?_,
    isCoprime_sub_intCast_mul_ringOfIntegersComplexConj hβ hdvd c⟩
  simpa using hc

omit [IsCMField E] in
/-- A finite place `w` of `E` of prime absolute norm with `d ∉ w` is safe for `𝔑` and `β₀`, where
`β₀ + conj β₀ = 1` and `β₀ - conj β₀` divides `d ∈ ℤ`, as soon as `𝔑 ⊄ w` and `𝔑` lies in no
place above the conjugate of the place of `K₀` below `w`. -/
theorem IsSafePlace.of_prime_absNorm [IsCMField K₀] {β₀ : 𝓞 K₀} {d : ℤ} {𝔑 : Ideal (𝓞 E)}
    (hβ : β₀ + ringOfIntegersComplexConj K₀ β₀ = 1)
    (hdvd : β₀ - ringOfIntegersComplexConj K₀ β₀ ∣ (d : 𝓞 K₀)) {w : HeightOneSpectrum (𝓞 E)}
    (hq : (Ideal.absNorm w.asIdeal).Prime) (hd : (d : 𝓞 E) ∉ w.asIdeal) (hw : ¬ 𝔑 ≤ w.asIdeal)
    (hconj : ∀ v : HeightOneSpectrum (𝓞 E),
      v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal) :
    IsSafePlace β₀ 𝔑 w :=
  ⟨exists_sub_intCast_mem_of_prime_absNorm hβ hdvd hq hd, hw, hconj⟩

omit [IsCMField E] in
/-- **Almost all places of prime norm are safe.** Let `β₀ ∈ 𝓞 K₀` with `β₀ + conj β₀ = 1`, and
let `𝔑 ≠ ⊥`. Then only finitely many finite places of `E` of prime absolute norm are not safe for
`𝔑` and `β₀`. -/
theorem finite_prime_absNorm_and_not_isSafePlace [IsCMField K₀] {β₀ : 𝓞 K₀}
    {𝔑 : Ideal (𝓞 E)} (hβ : β₀ + ringOfIntegersComplexConj K₀ β₀ = 1) (h𝔑 : 𝔑 ≠ ⊥) :
    {w : HeightOneSpectrum (𝓞 E) |
      (Ideal.absNorm w.asIdeal).Prime ∧ ¬ IsSafePlace β₀ 𝔑 w}.Finite := by
  -- `β₀ - conj β₀ ≠ 0`: otherwise `2 β₀ = 1`, but `2` is not a unit as its norm is a power of `2`.
  have hs : β₀ - ringOfIntegersComplexConj K₀ β₀ ≠ 0 := fun hs ↦ by
    have h2 := (IsUnit.of_mul_eq_one (a := (2 : 𝓞 K₀)) β₀ (by linear_combination hβ + hs)).map
      (Algebra.norm ℤ)
    rw [← map_ofNat (algebraMap ℤ (𝓞 K₀)), Algebra.norm_algebraMap,
      isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff] at h2
    omega
  -- A nonzero integer `d` divisible by `β₀ - conj β₀`: the norm of the ideal it generates.
  obtain ⟨d, hd, hdvd⟩ : ∃ d : ℤ, d ≠ 0 ∧ β₀ - ringOfIntegersComplexConj K₀ β₀ ∣ (d : 𝓞 K₀) :=
    ⟨Ideal.absNorm (Ideal.span {β₀ - ringOfIntegersComplexConj K₀ β₀}), by simpa using hs,
      by rw [Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)⟩
  have : Finite {v : HeightOneSpectrum (𝓞 E) // 𝔑 ≤ v.asIdeal} :=
    Ideal.finite_heightOneSpectrum_le h𝔑
  have hN : {v : HeightOneSpectrum (𝓞 E) | 𝔑 ≤ v.asIdeal}.Finite := Set.toFinite _
  -- Outside the places containing `d` or `𝔑`, and those above the conjugate of the place of `K₀`
  -- below a place containing `𝔑`, every place of prime norm is safe.
  refine (((finite_setOf_mem_asIdeal (Int.cast_ne_zero.mpr hd)).union hN).union
    (primesAbove_finite (𝓞 K₀) (𝓞 E) ((hN.image (under (𝓞 K₀))).image conjPlace))).subset
    fun w ⟨hq, hw⟩ ↦ ?_
  by_contra hmem
  simp only [Set.mem_union, not_or] at hmem
  refine hw (IsSafePlace.of_prime_absNorm hβ hdvd hq hmem.1.1 hmem.1.2 fun v hv hvN ↦ hmem.2 ?_)
  exact (mem_primesAbove_iff ..).mpr ⟨_, ⟨v, hvN, rfl⟩, by rw [hv, conjPlace_conjPlace]⟩

end TauCeti
