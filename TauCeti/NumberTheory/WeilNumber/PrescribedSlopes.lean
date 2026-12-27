/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.PadicPrescribedCounts
public import TauCeti.NumberTheory.WeilNumber.TateInvariant
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.DivisibleLocalDegree
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.LocalDegree
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.WeilNumber.ComplexConj
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# CM types with the slopes of a Weil number

Let `π` be a Weil `q`-number of weight `1` with `q = p ^ a`, in a number field `K` that is totally
real or CM, for example `K = ℚ(π)`. Its *slope* at a prime `v` of `K` over `p` is
`λ_v = ord_v(π) / ord_v(q)`, a rational number between `0` and `1`. This file constructs a CM
field `L` containing `K` and a CM type `Φ` of `L` whose distribution over the places of `L` above
`p` is given by these slopes.

Fix an embedding `ι` of `ℂ` into an algebraically closed normed field `Ω` over `ℚ_[p]`, for
example `ℂ_[p]`, and let `H_w` be the set of complex embeddings `φ` of `L` such that `ι ∘ φ`
induces the place `w`. It has `[L_w : ℚ_[p]]` elements. The CM type satisfies
`#(Φ ∩ H_w) = λ_v #H_w` for every place `w` of `L` above a place `v` of `K`. In terms of Tate's
local invariant `tateInvariant a π w = f(w) ord_w(π) / a` of the image of `π` in `L`, this says
`#(Φ ∩ H_w) = tateInvariant a π w`, and `λ_v` is also `ord_w(π) / ord_w(q)`.

The field `L` is a CM extension of `K` whose local degrees `[L_w : K_v]` at the places over `p`
are divisible by `a`; then `[L_w : ℚ_[p]] λ_v = [L_w : K_v] f(v) ord_v(π) / a` is an integer.
Complex conjugation exchanges `w` with its conjugate place `conj w`, and the relation
`π conj(π) = q` gives `λ_w + λ_(conj w) = 1`, the counting law that a CM type must obey.
The resulting CM type need not be primitive.

## Main results

* `TauCeti.IsWeilNumber.exists_isCMField_cmType_ncard_eq_tateInvariant`: the CM field `L` and the
  CM type `Φ` with `#(Φ ∩ H_w) = tateInvariant a π w`.
* `TauCeti.IsWeilNumber.exists_isCMField_cmType_ncard_eq_mul_slope`: the same CM type, with
  `#(Φ ∩ H_w) = #H_w ord_v(π) / ord_v(q)` for the place `v` of `K` under `w`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki 352 (1968/69), §3 Lemma 2, pp. 100–101, and §4 after Lemma 5,
  pp. 104–105.
-/

public section

universe u

open Ideal IsDedekindDomain NumberField NumberField.IsCMField UniqueFactorizationMonoid
open scoped AdicCompletionExtension

namespace TauCeti

namespace IsWeilNumber

variable {K : Type u} [Field K] [NumberField K] {p a : ℕ} [Fact p.Prime] {π : 𝓞 K}
  {Ω : Type*} [NormedField Ω] [NormedAlgebra ℚ_[p] Ω] [IsAlgClosed Ω]

/-- The local invariant of a Weil `p ^ a`-number in an extension `L` of `K` is an integer if `a`
divides the local degrees `[L_w : K_v]` at the places over `p`. -/
private theorem exists_natCast_eq_tateInvariant_algebraMap {L : Type*} [Field L] [NumberField L]
    [Algebra K L] (hπL : IsWeilNumber ((p : ℝ) ^ a) 1 ((algebraMap (𝓞 K) (𝓞 L) π : 𝓞 L) : L))
    (hdvd : ∀ (v : HeightOneSpectrum (𝓞 K)), (p : 𝓞 K) ∈ v.asIdeal →
      ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
        a ∣ Module.finrank (v.adicCompletion K) (w.adicCompletion L))
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ m : ℕ, (m : ℚ) = tateInvariant a (algebraMap (𝓞 K) (𝓞 L) π) w.asIdeal := by
  classical
  by_cases hpw : (p : 𝓞 L) ∈ w.asIdeal
  swap
  · have hπL' : IsWeilNumber ((p : ℝ) ^ a) (1 : ℕ)
        ((algebraMap (𝓞 K) (𝓞 L) π : 𝓞 L) : L) := by exact_mod_cast hπL
    exact ⟨0, by rw [hπL'.tateInvariant_eq_zero hpw, Nat.cast_zero]⟩
  -- The place `v` of `K` under `w` lies over `p`.
  have hpv : (p : 𝓞 K) ∈ w.asIdeal.under (𝓞 K) := by
    rwa [Ideal.mem_comap, map_natCast]
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨w.asIdeal.under (𝓞 K), inferInstance,
      fun h ↦ (Fact.out : p.Prime).ne_zero (by simpa [h] using hpv)⟩
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  obtain ⟨k, hk⟩ := hdvd v hpv w
  rw [HeightOneSpectrum.finrank_adicCompletion] at hk
  refine ⟨k * (v.asIdeal.inertiaDeg ℤ * (normalizedFactors (span {π})).count v.asIdeal), ?_⟩
  have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun ha ↦ by simpa [ha] using hπL.one_lt
  rw [tateInvariant_algebraMap a π w.ne_bot (v := v.asIdeal), hk, tateInvariant_def]
  push_cast
  field_simp

/-- **CM types with the slopes of a Weil number.** Let `π` be an integer of a totally real or CM
number field `K` that is a Weil `p ^ a`-number of weight `1`, and let `ι` embed `ℂ` into an
algebraically closed normed field over `ℚ_[p]`. There are a CM field `L` containing `K` and a CM
type `Φ` of `L` such that, at every finite place `w` of `L`, the number of embeddings `φ` in `Φ`
for which `ι ∘ φ` induces `w` is Tate's local invariant `f(w) ord_w(π) / a` of `π` at `w`. -/
theorem exists_isCMField_cmType_ncard_eq_tateInvariant (hK : IsTotallyReal K ∨ IsCMField K)
    (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) (ι : ℂ →+* Ω) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), IsCMField L ∧
      ∃ Φ : CMType L, ∀ w : HeightOneSpectrum (𝓞 L),
        (((Φ : Set (L →+* ℂ)) ∩ {φ | (ι.comp φ).padicPrime p = w}).ncard : ℚ) =
          tateInvariant a (algebraMap (𝓞 K) (𝓞 L) π) w.asIdeal := by
  classical
  have ha : a ≠ 0 := fun ha ↦ by simpa [ha] using hπ.one_lt
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨L, _, _, _, hL, hdvd⟩ :=
    TauCeti.NumberField.exists_isCMField_forall_dvd_finrank_adicCompletion K hK ha
      (finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 hp : (p : 𝓞 K) ≠ 0)).toFinset
  refine ⟨L, inferInstance, inferInstance, inferInstance, hL, ?_⟩
  set πL := algebraMap (𝓞 K) (𝓞 L) π
  have hπL : IsWeilNumber ((p ^ a : ℕ) : ℝ) (1 : ℕ) (πL : L) := by
    have hcoe : (πL : L) = algebraMap K L (π : K) := by
      simp only [πL, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    rw [hcoe, isWeilNumber_map_iff]
    exact_mod_cast hπ
  choose n hn using exists_natCast_eq_tateInvariant_algebraMap (by exact_mod_cast hπL)
    fun v hv w _ ↦ (hdvd v (by simpa using hv) w).1
  -- The counting law `n w + n (conj w) = #H_w` of a CM type.
  have hcount (w : HeightOneSpectrum (𝓞 L)) :
      n w + n w.conjPlace = {φ : L →+* ℂ | (ι.comp φ).padicPrime p = w}.ncard := by
    by_cases hpw : (p : 𝓞 L) ∈ w.asIdeal
    · -- Over `p`, the invariants at `w` and at its conjugate add up to `e(w) f(w) = #H_w`.
      have : w.asIdeal.LiesOver (span {(p : ℤ)}) :=
        (NumberField.liesOver_span_natCast_iff w.isPrime.ne_top).2 hpw
      have hconj : πL * (ringOfIntegersComplexConj L).toRingEquiv πL = (p : 𝓞 L) ^ a := by
        simpa using (isWeilNumber_iff_mul_ringOfIntegersComplexConj_eq.1 hπL).2
      have h := tateInvariant_add_tateInvariant_map (v := w.asIdeal) (Nat.cast_ne_zero.2 hp) ha _
        hconj
      have hmap :
          w.asIdeal.map (ringOfIntegersComplexConj L).toRingEquiv = w.conjPlace.asIdeal := by
        rw [HeightOneSpectrum.asIdeal_conjPlace, ← map_ringOfIntegersComplexConj_eq_smul]
        simp
      rw [← hn, hmap, ← hn] at h
      rw [RingHom.ncard_setOf_padicPrime_comp_eq ι hpw]
      exact_mod_cast h
    · -- Away from `p`, there are no embeddings and both invariants vanish.
      have hzero (u : HeightOneSpectrum (𝓞 L)) (hu : (p : 𝓞 L) ∉ u.asIdeal) : n u = 0 := by
        have hπL' : IsWeilNumber ((p : ℝ) ^ a) (1 : ℕ) (πL : L) := by exact_mod_cast hπL
        exact_mod_cast (hn u).trans (hπL'.tateInvariant_eq_zero hu)
      rw [hzero w hpw, hzero _ (by rwa [HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff]),
        RingHom.setOf_padicPrime_comp_eq_eq_empty ι hpw,
        Set.ncard_empty]
  obtain ⟨Φ, hΦ⟩ := (CMType.exists_ncard_inter_setOf_padicPrime_eq_iff ι p n).2 hcount
  exact ⟨Φ, fun w ↦ by rw [hΦ w, hn w]⟩

/-- **CM types with prescribed slopes.** Let `π` be an integer of a totally real or CM number field
`K` that is a Weil `q`-number of weight `1`, for `q = p ^ a`, and let `ι` embed `ℂ` into an
algebraically closed normed field over `ℚ_[p]`. There are a CM field `L` containing `K` and a CM
type `Φ` of `L` with the following property. Let `w` be a finite place of `L`, `v` the place of
`K` under it, and `H_w` the set of complex embeddings `φ` of `L` such that `ι ∘ φ` induces `w`.
Then `#(Φ ∩ H_w) = #H_w λ_v`, where `λ_v = ord_v(π) / ord_v(q)` is the slope of `π` at `v`. -/
theorem exists_isCMField_cmType_ncard_eq_mul_slope (hK : IsTotallyReal K ∨ IsCMField K)
    (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) (ι : ℂ →+* Ω) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), IsCMField L ∧
      ∃ Φ : CMType L, ∀ w : HeightOneSpectrum (𝓞 L),
        (((Φ : Set (L →+* ℂ)) ∩ {φ | (ι.comp φ).padicPrime p = w}).ncard : ℚ) =
          {φ : L →+* ℂ | (ι.comp φ).padicPrime p = w}.ncard *
            (multiplicity (w.asIdeal.under (𝓞 K)) (span {π}) /
              multiplicity (w.asIdeal.under (𝓞 K)) (span {(p : 𝓞 K) ^ a}) : ℚ) := by
  classical
  obtain ⟨L, _, _, _, hL, Φ, hΦ⟩ := exists_isCMField_cmType_ncard_eq_tateInvariant hK hπ ι
  refine ⟨L, inferInstance, inferInstance, inferInstance, hL, Φ, fun w ↦ ?_⟩
  by_cases hpw : (p : 𝓞 L) ∈ w.asIdeal
  · set v := w.asIdeal.under (𝓞 K)
    have : v.LiesOver (span {(p : ℤ)}) :=
      (NumberField.liesOver_span_natCast_iff IsPrime.ne_top').2 (by rwa [mem_comap, map_natCast])
    rw [hΦ, RingHom.ncard_setOf_padicPrime_comp_eq ι hpw,
      tateInvariant_algebraMap a π w.ne_bot (v := v),
      tateInvariant_eq_mul_div (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
      ← Ideal.count_normalizedFactors_eq_multiplicity,
      ← Ideal.count_normalizedFactors_eq_multiplicity,
      ramificationIdx_tower (R := ℤ) v w.asIdeal, inertiaDeg_tower (R := ℤ) v w.asIdeal]
    push_cast
    ring
  · rw [RingHom.setOf_padicPrime_comp_eq_eq_empty ι hpw, Set.inter_empty, Set.ncard_empty,
      Nat.cast_zero, zero_mul]

end IsWeilNumber

end TauCeti
