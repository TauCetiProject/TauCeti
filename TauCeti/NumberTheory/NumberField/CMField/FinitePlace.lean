/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# The conjugate of a finite place of a CM field

Complex conjugation `x ↦ conj x` of a CM field `E` permutes its finite places: the conjugate
`conj w` of a finite place `w` (`IsDedekindDomain.HeightOneSpectrum.conjPlace`) is its image under
the isomorphism of rings of integers induced by `complexConj E`, and is the unique finite place
with `|conj x|_{conj w} = |x|_w` for `x ∈ E`. Conjugation of finite places is an involution. The
places `w` with `conj w ≠ w` lie above the places of the maximal real subfield `E⁺` that split in
`E`; at them, conjugation of the adeles of `E` exchanges the completions at `w` and at `conj w`.

## Main declarations

* `IsDedekindDomain.HeightOneSpectrum.conjPlace`: the conjugate of a finite place.
* `IsDedekindDomain.HeightOneSpectrum.valuation_conjPlace`: `|conj x|_{conj w} = |x|_w`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_complexConj`: `|conj x|_w = |x|_{conj w}`, and
  `IsDedekindDomain.HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq`: conjugation preserves
  the valuation of a place fixed by conjugation.
* `IsDedekindDomain.HeightOneSpectrum.map_asIdeal_of_conjPlace_eq`: the ideal of a place fixed by
  conjugation is stable under conjugation of the integers.
* `IsDedekindDomain.HeightOneSpectrum.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq`:
  membership in the ideal of a self-conjugate finite place is preserved by complex conjugation.
* `IsDedekindDomain.HeightOneSpectrum.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm`: at a
  self-conjugate place of prime norm, conjugation acts trivially modulo the place.
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm`: if `𝓞 E` contains `i` with
  `i ^ 2 = -1` and `β` with `β + conj β = 1`, every finite place of prime norm is split.
* `TauCeti.NumberField.IsCMField.finite_setOf_sub_ringOfIntegersComplexConj_mem`: for
  `conj y ≠ y`, only finitely many finite places contain `y - conj y`.
* `TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq`: only finitely many finite
  places of prime norm are fixed by conjugation.
* `IsDedekindDomain.HeightOneSpectrum.eq_conjPlace_iff`: the conjugate place is the only finite
  place with this property.
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_conjPlace`: conjugation of finite places is an
  involution.
* `IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_pair`,
  `IsDedekindDomain.HeightOneSpectrum.preimage_conjPlace_compl_pair`: `{w, w.conjPlace}` and its
  complement are stable under `conjPlace`.

## Provenance

`IsDedekindDomain.HeightOneSpectrum.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq`,
`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm` (from `New.isSplit_of_q_prime`)
and `TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq` (from
`New.finite_prime_q_star_eq`) are adapted from
`grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField NumberField.IsCMField

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The **conjugate** `conj w` of a finite place `w` of a CM field: its image under complex
conjugation, the unique finite place with `|conj x|_{conj w} = |x|_w` for `x ∈ E`
(`valuation_conjPlace`, `eq_conjPlace_iff`). -/
noncomputable def conjPlace (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) :=
  equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv) w

/-- The conjugate place carries the valuation of `w` along conjugation:
`|conj x|_{conj w} = |x|_w`. -/
@[simp]
theorem valuation_conjPlace (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    w.conjPlace.valuation E (complexConj E x) = w.valuation E x :=
  RingEquiv.valuation_equivOfRingEquiv _ w x

/-- **The conjugate place is characterised by its valuation**: `w'` is the conjugate of `w`
exactly when `|conj x|_{w'} = |x|_w` for all `x ∈ E`. -/
theorem eq_conjPlace_iff {w w' : HeightOneSpectrum (𝓞 E)} :
    w' = w.conjPlace ↔ ∀ x : E, w'.valuation E (complexConj E x) = w.valuation E x :=
  RingEquiv.eq_equivOfRingEquiv_iff _

/-- Conjugation of finite places is an involution. -/
@[simp]
theorem conjPlace_conjPlace (w : HeightOneSpectrum (𝓞 E)) : w.conjPlace.conjPlace = w :=
  (eq_conjPlace_iff.2 fun x ↦ by
    rw [← valuation_conjPlace w (complexConj E x), complexConj_apply_apply]).symm

/-- The pair `{w, w.conjPlace}` is stable under `conjPlace`. -/
@[simp]
theorem preimage_conjPlace_pair (w : HeightOneSpectrum (𝓞 E)) :
    conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace} := by
  ext u
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [Function.Involutive.eq_iff conjPlace_conjPlace,
    (Function.Involutive.injective conjPlace_conjPlace).eq_iff, or_comm]

/-- The complement of `{w, w.conjPlace}` is stable under `conjPlace`. -/
theorem preimage_conjPlace_compl_pair (w : HeightOneSpectrum (𝓞 E)) :
    conjPlace ⁻¹' ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ =
      ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ := by
  rw [Set.preimage_compl, preimage_conjPlace_pair]

/-- `|conj x|_w = |x|_{conj w}`: the valuation at `w` of a conjugate is the valuation at the
conjugate place. -/
theorem valuation_complexConj (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    w.valuation E ((complexConj E).toRingEquiv x) = w.conjPlace.valuation E x := by
  rw [AlgEquiv.coe_toRingEquiv, ← valuation_conjPlace w (complexConj E x),
    complexConj_apply_apply]

/-- At a place with `conj w = w`, complex conjugation preserves the `w`-adic valuation. -/
theorem valuation_complexConj_of_conjPlace_eq {w : HeightOneSpectrum (𝓞 E)}
    (h : w.conjPlace = w) (x : E) :
    w.valuation E ((complexConj E).toRingEquiv x) = w.valuation E x := by
  rw [valuation_complexConj, h]

/-- The ideal of a finite place fixed by conjugation is stable under conjugation of the
integers. -/
theorem map_asIdeal_of_conjPlace_eq {w : HeightOneSpectrum (𝓞 E)} (h : w.conjPlace = w) :
    w.asIdeal.map (ringOfIntegersComplexConj E) = w.asIdeal := by
  -- `conj w` is the transport of `w` along conjugation of the integers, whose ideal is the image
  -- of that of `w`
  have hw : w.conjPlace =
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv) w :=
    (eq_conjPlace_iff.2 (RingEquiv.valuation_equivOfRingEquiv _ w)).symm
  have := asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv) w
  rw [← hw, h] at this
  -- `ringOfIntegersComplexConj E` and `RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv`
  -- have the same underlying map, so the two images of `w.asIdeal` agree
  exact this.symm

/-- At a finite place fixed by conjugation, an integer lies in `w.asIdeal` if and only if its
complex conjugate does. -/
@[simp]
theorem ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq (w : HeightOneSpectrum (𝓞 E))
    (hw : w.conjPlace = w) (x : 𝓞 E) :
    ringOfIntegersComplexConj E x ∈ w.asIdeal ↔ x ∈ w.asIdeal := by
  conv_lhs => rw [← map_asIdeal_of_conjPlace_eq hw]
  exact Ideal.apply_mem_of_equiv_iff (f := (ringOfIntegersComplexConj E).toRingEquiv)

/-- At a self-conjugate finite place of prime norm, complex conjugation acts trivially modulo the
place: every residue class is the class of an integer, which conjugation fixes. -/
theorem sub_ringOfIntegersComplexConj_mem_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E))
    (hprime : (Ideal.absNorm w.asIdeal).Prime) (hw : w.conjPlace = w) (y : 𝓞 E) :
    y - ringOfIntegersComplexConj E y ∈ w.asIdeal := by
  have : Fact (Ideal.absNorm w.asIdeal).Prime := ⟨hprime⟩
  have hcard : Nat.card (𝓞 E ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n • (1 : 𝓞 E ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal y :=
    mem_zmultiples_of_prime_card hcard one_ne_zero
  have hmem : y - (n : 𝓞 E) ∈ w.asIdeal :=
    Ideal.Quotient.eq.mp (by simpa [zsmul_eq_mul] using hn.symm)
  have hconj_mem : ringOfIntegersComplexConj E (y - (n : 𝓞 E)) ∈ w.asIdeal :=
    (w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw _).mpr hmem
  have hdiff : y - ringOfIntegersComplexConj E y =
      (y - (n : 𝓞 E)) - ringOfIntegersComplexConj E (y - (n : 𝓞 E)) := by
    rw [map_sub, map_intCast]
    ring
  rw [hdiff]
  exact w.asIdeal.sub_mem hmem hconj_mem

/-- If `𝓞 E` contains a square root `i` of `-1` and an integer `β` with `β + conj β = 1`, then
every finite place of prime norm is split (`w.conjPlace ≠ w`): otherwise conjugation acts
trivially modulo `w`, so `w` contains `-i (i - conj i) = 2` and then
`2 β - (β - conj β) = 1`. -/
theorem conjPlace_ne_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E)) {i β : 𝓞 E}
    (hi_sq : i ^ 2 = -1) (hβ : β + ringOfIntegersComplexConj E β = 1)
    (hprime : (Ideal.absNorm w.asIdeal).Prime) : w.conjPlace ≠ w := by
  intro hw
  have hsub := w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw
  have h2 : (2 : 𝓞 E) ∈ w.asIdeal := by
    convert w.asIdeal.mul_mem_left (-i) (hsub i) using 1
    rw [ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hi_sq]
    linear_combination 2 * hi_sq
  have hone : (1 : 𝓞 E) = 2 * β - (β - ringOfIntegersComplexConj E β) := by
    linear_combination -hβ
  exact w.isPrime.one_notMem (hone ▸ w.asIdeal.sub_mem (w.asIdeal.mul_mem_right β h2) (hsub β))

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.NumberField.IsCMField

open IsDedekindDomain

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- For an integer `y` of a CM field with `conj y ≠ y`, only finitely many finite places contain
`y - conj y`. -/
theorem finite_setOf_sub_ringOfIntegersComplexConj_mem {y : 𝓞 E}
    (hy : ringOfIntegersComplexConj E y ≠ y) :
    {w : HeightOneSpectrum (𝓞 E) | y - ringOfIntegersComplexConj E y ∈ w.asIdeal}.Finite := by
  have : Ideal.span {y - ringOfIntegersComplexConj E y} ≠ 0 := by
    simpa [sub_eq_zero] using hy.symm
  simpa only [← Ideal.dvd_span_singleton] using Ideal.finite_factors this

variable (E) in
/-- In any CM number field `E`, only finitely many finite places of prime norm are fixed by
complex conjugation. -/
theorem finite_prime_absNorm_and_conjPlace_eq :
    {w : HeightOneSpectrum (𝓞 E) | (Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace = w}.Finite := by
  obtain ⟨y, hy⟩ := exists_ringOfIntegersComplexConj_ne (K := E)
  exact (finite_setOf_sub_ringOfIntegersComplexConj_mem hy).subset fun w ⟨hprime, hw⟩ ↦
    w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw y

end TauCeti.NumberField.IsCMField
