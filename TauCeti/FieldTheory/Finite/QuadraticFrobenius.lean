/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Quadratic Frobenius bases and star-compatible lifts over finite fields

For a finite field `K` of order `q = Nat.card K` and a commutative domain `L` over `K`, any
`e ∈ L` with `e ^ q ^ 2 = e` and `e ^ q ≠ e` forms a `K`-basis `{1, e}` for `q ^ 2`-fixed points
(`TauCeti.FiniteField.existsUnique_add_mul_of_pow_sq_eq`), with `q`-power action
`m + n * e ↦ m + n * e ^ q` (`TauCeti.FiniteField.add_mul_pow_natCard`). Specializing to `ZMod p`
gives `m, n < p` (`TauCeti.FiniteField.exists_natCast_add_natCast_mul_eq_of_pow_sq_eq`) and
star-compatible lifts along `φ : R →+* L` from any `StarRing` `R`
(`RingHom.exists_map_eq_and_map_star_eq_pow_of_pow_sq_eq`,
`RingHom.exists_map_eq_and_map_star_eq_pow_of_pow_eq`).

## Main results

* `TauCeti.FiniteField.add_mul_pow_natCard`:
  `(algebraMap K L m + algebraMap K L n * e) ^ q = algebraMap K L m + algebraMap K L n * e ^ q`.
* `TauCeti.FiniteField.existsUnique_add_mul_of_pow_sq_eq`:
  unique `{1, e}` representation for `z ^ q ^ 2 = z` when `e ^ q ^ 2 = e` and `e ^ q ≠ e`.
* `TauCeti.FiniteField.exists_natCast_add_natCast_mul_eq_of_pow_sq_eq`:
  characteristic-`p` form with `m, n < p` and `m + n * e ^ p = z ^ p`.
* `RingHom.exists_map_eq_and_map_star_eq_pow_of_pow_sq_eq`,
  `RingHom.exists_map_eq_and_map_star_eq_pow_of_pow_eq`:
  star-compatible lifting of `p ^ 2`- and `p`-Frobenius fixed points along `φ : R →+* L`.

## Provenance

Adapted from `New.QuadField.exists_map_eq_and_map_star_eq_pow` in
`grh/src/Lib/General/NumberTheory/PadicLimitsValuation.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `𝓞 (QuadField d)` and `Field k` (`p ≠ 2`) to arbitrary `[Semiring R] [StarRing R]`
and commutative domains `L` over any finite field `K` (including characteristic `2`).
-/

public section

namespace TauCeti.FiniteField

section General

variable {K L : Type*} [Field K] [Finite K] [CommRing L] [Algebra K L]

/-- In a commutative algebra `L` over a finite field `K` of cardinality `q`, raising
`algebraMap K L m + algebraMap K L n * e` to the `q`-th power fixes `m` and `n`. -/
theorem add_mul_pow_natCard (m n : K) (e : L) :
    (algebraMap K L m + algebraMap K L n * e) ^ Nat.card K =
      algebraMap K L m + algebraMap K L n * e ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [map_mul, _root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card,
    AlgHom.commutes] using
    map_add (_root_.FiniteField.frobeniusAlgHom K L) (algebraMap K L m) (algebraMap K L n * e)

/-- In a commutative domain `L` over a finite field `K` of cardinality `q`, any `e ∈ L` with
`e ^ q ^ 2 = e` and `e ^ q ≠ e` forms a `K`-basis `{1, e}` for the `q ^ 2`-power fixed points:
every `z ∈ L` with `z ^ q ^ 2 = z` is uniquely `algebraMap K L m + algebraMap K L n * e`. -/
theorem existsUnique_add_mul_of_pow_sq_eq [IsDomain L] {e z : L}
    (he₂ : e ^ Nat.card K ^ 2 = e) (he : e ^ Nat.card K ≠ e) (hz : z ^ Nat.card K ^ 2 = z) :
    ∃! mn : K × K, algebraMap K L mn.1 + algebraMap K L mn.2 * e = z := by
  let _ := Fintype.ofFinite K
  set q := Nat.card K
  have hsq (a : L) : (a ^ q) ^ q = a ^ q ^ 2 := by rw [← pow_mul, sq]
  set δ : L := e - e ^ q
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr he.symm
  have hδ_pow : δ ^ q = -δ := by rw [sub_pow_natCard K L, hsq, he₂, neg_sub]
  have hneg : (-δ) ^ q = -δ ^ q := by
    simpa only [q, _root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
      map_neg (_root_.FiniteField.frobeniusAlgHom K L) δ
  have hδ_sq : δ ^ q ^ 2 = δ := by rw [← hsq, hδ_pow, hneg, hδ_pow, neg_neg]
  have hq2 : 2 ≤ q ^ 2 := by have : 2 ≤ q := Finite.one_lt_card; nlinarith
  set u : L := δ ^ (q ^ 2 - 2)
  have hδu : δ * u = 1 := by
    have h1 : δ * (δ * u - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← pow_add, Nat.add_sub_cancel' hq2, hδ_sq, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hδ_ne)
  have hu_pow : u ^ q = -u := mul_left_cancel₀ (neg_ne_zero.mpr hδ_ne) <|
    calc (-δ) * u ^ q = (δ * u) ^ q := by rw [mul_pow, hδ_pow]
      _ = 1 := by rw [hδu, one_pow]
      _ = (-δ) * (-u) := by rw [neg_mul_neg, hδu]
  have hn_fix : ((z - z ^ q) * u) ^ q = (z - z ^ q) * u := by
    rw [mul_pow, sub_pow_natCard K L, hsq, hz, hu_pow, mul_neg, ← neg_mul, neg_sub]
  obtain ⟨n, hn⟩ := (pow_natCard_eq_self_iff_mem_range_algebraMap _).mp hn_fix
  have hnδ : algebraMap K L n * δ = z - z ^ q := by
    rw [hn, mul_assoc, mul_comm u δ, hδu, mul_one]
  have hm_fix : (z - algebraMap K L n * e) ^ q = z - algebraMap K L n * e := by
    have hn_pow : algebraMap K L n ^ q = algebraMap K L n := by
      simpa only [q, _root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
        (_root_.FiniteField.frobeniusAlgHom K L).commutes n
    rw [sub_pow_natCard K L, mul_pow, hn_pow]
    linear_combination hnδ
  obtain ⟨m, hm⟩ := (pow_natCard_eq_self_iff_mem_range_algebraMap _).mp hm_fix
  refine ⟨(m, n), by linear_combination hm, fun ⟨m', n'⟩ hmn' ↦ ?_⟩
  have hpow' : algebraMap K L m' + algebraMap K L n' * e ^ q = z ^ q := by
    rw [← add_mul_pow_natCard, hmn']
  have hdiff : algebraMap K L (n' - n) * δ = 0 := by
    rw [map_sub, sub_mul]; linear_combination hmn' - hpow' - hnδ
  have hn_eq : n' = n := sub_eq_zero.mp <| (FaithfulSMul.algebraMap_injective K L) <| by
    simpa only [map_zero] using (mul_eq_zero.mp hdiff).resolve_right hδ_ne
  exact Prod.ext ((FaithfulSMul.algebraMap_injective K L) <| by
    linear_combination hmn' - hm - congrArg (algebraMap K L · * e) hn_eq) hn_eq

end General

section CharP

variable {L : Type*} [CommRing L] [IsDomain L] {p : ℕ} [CharP L p]

/-- In a commutative domain `L` of characteristic `p`, if `e ^ p ^ 2 = e`, `e ^ p ≠ e`, and
`z ^ p ^ 2 = z`, then `z = m + n * e` and `z ^ p = m + n * e ^ p` for some `m, n < p`. -/
theorem exists_natCast_add_natCast_mul_eq_of_pow_sq_eq {e z : L}
    (he₂ : e ^ p ^ 2 = e) (he : e ^ p ≠ e) (hz : z ^ p ^ 2 = z) :
    ∃ m n : ℕ, m < p ∧ n < p ∧ (m : L) + (n : L) * e = z ∧ (m : L) + (n : L) * e ^ p = z ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact (he (by simpa only [zero_pow (by decide : 2 ≠ 0)] using he₂)).elim
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero L p).resolve_right hp⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨⟨m, n⟩, h1, -⟩ := existsUnique_add_mul_of_pow_sq_eq (K := ZMod p) (e := e)
    (z := z) (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
  have h2 : algebraMap (ZMod p) L m + algebraMap (ZMod p) L n * e ^ p = z ^ p := by
    simpa only [hcard] using
      (add_mul_pow_natCard (K := ZMod p) m n e).symm.trans (congrArg (· ^ Nat.card (ZMod p)) h1)
  have hcast (c : ZMod p) : (c.val : L) = algebraMap (ZMod p) L c := by
    rw [← map_natCast (algebraMap (ZMod p) L), ZMod.natCast_zmod_val]
  exact ⟨m.val, n.val, m.val_lt, n.val_lt, by simpa only [hcast] using h1,
    by simpa only [hcast] using h2⟩

end CharP

end TauCeti.FiniteField

namespace RingHom

variable {R L : Type*} [Semiring R] [StarRing R] [CommRing L] [IsDomain L] {p : ℕ} [CharP L p]

/-- Lifting a `p ^ 2`-Frobenius fixed point `z` along a ring homomorphism `φ : R →+* L` from a
`StarRing` `R`: if `β ∈ R` maps to an element of `L` with `φ β ^ p ^ 2 = φ β`, `φ β ^ p ≠ φ β`,
and `φ (star β) = φ β ^ p`, then `z` lifts to `a ∈ R` with `φ (star a) = z ^ p`. -/
theorem exists_map_eq_and_map_star_eq_pow_of_pow_sq_eq (φ : R →+* L) {β : R}
    (hβ₂ : φ β ^ p ^ 2 = φ β) (hβ : φ β ^ p ≠ φ β) (hβ_star : φ (star β) = φ β ^ p)
    {z : L} (hz : z ^ p ^ 2 = z) :
    ∃ a : R, φ a = z ∧ φ (star a) = z ^ p := by
  obtain ⟨m, n, -, -, h1, h2⟩ :=
    TauCeti.FiniteField.exists_natCast_add_natCast_mul_eq_of_pow_sq_eq hβ₂ hβ hz
  refine ⟨(m : R) + (n : R) * β, by simp [h1], ?_⟩
  rw [star_add, star_mul, star_natCast, star_natCast, (Nat.commute_cast (star β) n).eq,
    map_add, map_mul, map_natCast, map_natCast, hβ_star, h2]

/-- Lifting a `p`-Frobenius fixed point `z` along a ring homomorphism `φ : R →+* L` from a
`StarRing` `R`: every `z ∈ L` with `z ^ p = z` lifts to `a ∈ R` with `φ a = z` and
`φ (star a) = z ^ p`. -/
theorem exists_map_eq_and_map_star_eq_pow_of_pow_eq (φ : R →+* L) {z : L} (hz : z ^ p = z) :
    ∃ a : R, φ a = z ∧ φ (star a) = z ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨1, by simpa only [pow_zero, map_one] using hz, by simp⟩
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero L p).resolve_right hp⟩
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨m, hm⟩ :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := ZMod p) z).mp
      (by rwa [hcard])
  have hm' : (m.val : L) = z := by
    rw [← map_natCast (algebraMap (ZMod p) L), ZMod.natCast_zmod_val, hm]
  exact ⟨(m.val : R), by simp [hm'], by simp [star_natCast, hm', hz]⟩

end RingHom
