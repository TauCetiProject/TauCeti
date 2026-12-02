/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.FieldTheory.Finite.InvolutionNorm

/-!
# Residue fields at self-conjugate finite places of a CM field

Let `E` be a CM number field and `w : HeightOneSpectrum (𝓞 E)` a finite place fixed by complex
conjugation (`w.conjPlace = w`). This file collects arithmetic consequences for the residue field
`𝓞 E ⧸ w.asIdeal` and the absolute norm `Ideal.absNorm w.asIdeal`:

* If `𝓞 E` contains an integer `β` with `β + conj β = 1`, then no divisor `a` of `β * conj β`
  lies in `w.asIdeal` (`IsDedekindDomain.HeightOneSpectrum.notMem_asIdeal_of_conjPlace_eq`). In
  particular, if `2 ∣ β * conj β`, then every place above `2` is split (`w.conjPlace ≠ w`).
* If `𝓞 E` contains a square root `i` of `-1` and `2 ∉ w.asIdeal`, then complex conjugation
  descends to an involution of the residue field moving `i`, so `Ideal.absNorm w.asIdeal = r ^ 2`
  with `r % 4 = 3` (`IsDedekindDomain.HeightOneSpectrum.exists_sq_eq_absNorm_of_conjPlace_eq`).
* If `𝓞 E` contains both `i` with `i ^ 2 = -1` and `β` with `β + conj β = 1`, then every finite
  place of prime norm is split (`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm`).
* For an arbitrary CM field `E`, without any root-of-unity hypothesis, only finitely many finite
  places of prime norm are fixed by complex conjugation
  (`TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq`).

## Main results

* `IsDedekindDomain.HeightOneSpectrum.notMem_asIdeal_of_conjPlace_eq`: if `w.conjPlace = w` and
  `β + conj β = 1`, then any divisor of `β * conj β` lies outside `w.asIdeal`.
* `IsDedekindDomain.HeightOneSpectrum.exists_sq_eq_absNorm_of_conjPlace_eq`: if `𝓞 E` contains
  `i` with `i ^ 2 = -1` and `2 ∉ w.asIdeal`, then `w.conjPlace = w` implies
  `Ideal.absNorm w.asIdeal = r ^ 2` with `r % 4 = 3`.
* `IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_prime_absNorm`: if `𝓞 E` contains `i` with
  `i ^ 2 = -1` and `β` with `β + conj β = 1`, then every finite place of prime norm is split.
* `TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq`: in any CM field `E`,
  only finitely many finite places of prime norm are fixed by complex conjugation.

## Provenance

Adapted from `New.two_notMem_of_star_eq`, `New.exists_sq_eq_q_of_star_eq`,
`New.finite_prime_q_star_eq`, and `New.isSplit_of_q_prime` in
`grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary divisors of `β * conj β`,
weakening `exists_sq_eq_absNorm_of_conjPlace_eq` to `(2 : 𝓞 E) ∉ w.asIdeal`, dropping the
redundant `conj i = -i` and `2 ∣ β * conj β` hypotheses, and reusing
`NumberField.IsCMField.ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one`.
-/

public section

open NumberField NumberField.IsCMField

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

private theorem sub_ringOfIntegersComplexConj_mem_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E))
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

/-- If `w` is a self-conjugate finite place of a CM field `E` and `β ∈ 𝓞 E` satisfies
`β + conj β = 1`, then no divisor `a` of `β * conj β` lies in `w.asIdeal`. In particular, taking
`a = 2` shows that places above `2` are split whenever `2 ∣ β * conj β`. -/
theorem notMem_asIdeal_of_conjPlace_eq (w : HeightOneSpectrum (𝓞 E)) {β a : 𝓞 E}
    (hβ : β + ringOfIntegersComplexConj E β = 1)
    (ha : a ∣ β * ringOfIntegersComplexConj E β) (hw : w.conjPlace = w) :
    a ∉ w.asIdeal := by
  intro ha_mem
  have hconj := w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw
  have hβ_mem : β ∈ w.asIdeal :=
    (w.isPrime.mem_or_mem (w.asIdeal.mem_of_dvd ha ha_mem)).elim id (hconj β).mp
  exact w.isPrime.one_notMem (hβ ▸ w.asIdeal.add_mem hβ_mem ((hconj β).mpr hβ_mem))

/-- If the ring of integers of a CM field `E` contains a square root `i` of `-1` and `w` is a
self-conjugate finite place not lying above `2`, then `Ideal.absNorm w.asIdeal = r ^ 2` with
`r % 4 = 3`. -/
theorem exists_sq_eq_absNorm_of_conjPlace_eq (w : HeightOneSpectrum (𝓞 E)) {i : 𝓞 E}
    (hi_sq : i ^ 2 = -1) (h2 : (2 : 𝓞 E) ∉ w.asIdeal) (hw : w.conjPlace = w) :
    ∃ r : ℕ, r ^ 2 = Ideal.absNorm w.asIdeal ∧ r % 4 = 3 := by
  let : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let π : 𝓞 E →+* 𝓞 E ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  let τ : 𝓞 E ⧸ w.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    Ideal.quotientMap w.asIdeal (ringOfIntegersComplexConj E)
      fun x hx ↦ (w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw x).mpr hx
  have hτ_mk (x : 𝓞 E) : τ (π x) = π (ringOfIntegersComplexConj E x) := rfl
  have hτ : ∀ z, τ (τ z) = z :=
    Ideal.Quotient.mk_surjective.forall.mpr fun x ↦ by
      rw [hτ_mk, hτ_mk, ringOfIntegersComplexConj_apply_apply]
  have hi_conj : ringOfIntegersComplexConj E i = -i :=
    ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hi_sq
  have hπi_sq : π i ^ 2 = -1 := by rw [← map_pow, hi_sq, map_neg, map_one]
  have htwo_ne : (2 : 𝓞 E ⧸ w.asIdeal) ≠ 0 := fun h2q ↦
    h2 (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h2q))
  have hτ_πi : τ (π i) ≠ π i := by
    intro h
    have hneg : τ (π i) = -π i := by rw [hτ_mk, hi_conj, map_neg]
    have h2i : (2 : 𝓞 E ⧸ w.asIdeal) * π i = 0 := by
      rw [two_mul, ← sub_neg_eq_add, ← hneg, h, sub_self]
    have hπi_ne : π i ≠ 0 := fun h0 ↦ by
      have : (-1 : 𝓞 E ⧸ w.asIdeal) = 0 := by rw [← hπi_sq, h0, zero_pow two_ne_zero]
      exact neg_ne_zero.mpr one_ne_zero this
    exact (mul_eq_zero.mp h2i).elim htwo_ne hπi_ne
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨Nat.card {x : 𝓞 E ⧸ w.asIdeal // τ x = x},
    TauCeti.FiniteField.card_fixed_of_sq_eq_neg_one hτ hπi_sq hτ_πi⟩

/-- If `𝓞 E` contains a square root `i` of `-1` and an integer `β` with `β + conj β = 1`, then
every finite place of prime norm is split (`w.conjPlace ≠ w`). -/
theorem conjPlace_ne_of_prime_absNorm (w : HeightOneSpectrum (𝓞 E)) {i β : 𝓞 E}
    (hi_sq : i ^ 2 = -1) (hβ : β + ringOfIntegersComplexConj E β = 1)
    (hprime : (Ideal.absNorm w.asIdeal).Prime) : w.conjPlace ≠ w := by
  intro hw
  by_cases h2 : (2 : 𝓞 E) ∈ w.asIdeal
  · have hsub : β - ringOfIntegersComplexConj E β ∈ w.asIdeal :=
      w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw β
    have hone : (1 : 𝓞 E) = 2 * β - (β - ringOfIntegersComplexConj E β) := by
      rw [← hβ]; ring
    exact w.isPrime.one_notMem
      (hone ▸ w.asIdeal.sub_mem (w.asIdeal.mul_mem_right β h2) hsub)
  · obtain ⟨r, hr, -⟩ := w.exists_sq_eq_absNorm_of_conjPlace_eq hi_sq h2 hw
    exact Nat.Prime.not_prime_pow le_rfl (hr ▸ hprime)

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.NumberField.IsCMField

open IsDedekindDomain

/-- In any CM number field `E`, only finitely many finite places of prime norm are fixed by
complex conjugation. -/
theorem finite_prime_absNorm_and_conjPlace_eq (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    {w : HeightOneSpectrum (𝓞 E) | (Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace = w}.Finite := by
  obtain ⟨y, hy⟩ := exists_ringOfIntegersComplexConj_ne (K := E)
  have hsub_ne : y - ringOfIntegersComplexConj E y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hdivisors :
      {w : HeightOneSpectrum (𝓞 E) | y - ringOfIntegersComplexConj E y ∈ w.asIdeal}.Finite := by
    simpa [← Ideal.dvd_span_singleton] using
      Ideal.finite_factors (I := Ideal.span {y - ringOfIntegersComplexConj E y})
        (by simpa [Ideal.span_singleton_eq_bot] using hsub_ne)
  exact hdivisors.subset fun w ⟨hprime, hw⟩ ↦
    w.sub_ringOfIntegersComplexConj_mem_of_prime_absNorm hprime hw y

end TauCeti.NumberField.IsCMField
