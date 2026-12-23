/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.NumberTheory.Enclosure.Padic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Basic

/-!
# Embeddings of number fields into `ℚ_[p]`

A ring embedding `φ : K →+* ℚ_[p]` of a number field carries the ring of integers `𝓞 K` into
`ℤ_[p]`, because `ℤ_[p]` is integrally closed in `ℚ_[p]`. Reducing modulo `p` then gives a
surjection `𝓞 K → 𝔽_p`, whose kernel is the prime `φ.padicPrime p` of `φ`, the integers `x` with
`‖φ x‖ < 1` (`RingHom.mem_padicPrime_iff`). So this prime of `𝓞 K` above `p` has residue field
`𝔽_p`, that is residue degree one. This is how an embedding into `ℚ_[p]` is seen by the Frobenius
at `p`: at a prime unramified in a Galois closure, a residue-degree-one prime is the same as a
Frobenius element fixing the corresponding coset.

The prime is also unramified over `p` (`RingHom.ramificationIdx_padicPrime`), and `v_p ∘ φ` is
its normalized valuation: for `x ≠ 0`, the valuation of `x` at `φ.padicPrime p` is
`exp (-v_p(φ x))` (`RingHom.valuation_padicPrime_eq_exp_neg_valuation`). So valuations at this
prime are read off from `p`-adic approximations of `φ x`: an enclosure `(c, N)` of `φ x` whose
record has valuation component `v < N` certifies that the valuation of `x` at `φ.padicPrime p` is
`exp (-v)` (`RingHom.valuation_padicPrime_eq_exp_neg_normalizedVal`).

The converse, for a prime of ramification index and residue degree one, whose completion is
`ℚ_[p]`, is not proved here. Residue degree one alone does not suffice: `2` is totally ramified in
`ℚ(∛2)`, so the prime above it has residue degree one, but `ℚ(∛2)` does not embed in `ℚ_[2]`.

## Main results

* `RingHom.inertiaDeg_padicPrime`: the prime of an embedding of a number field into `ℚ_[p]` has
  residue degree one over the prime of `𝓞 ℚ` above `p`.
* `RingHom.valuation_padicPrime_eq_exp_neg_valuation`: its valuation at `x ≠ 0` is
  `exp (-v_p(φ x))`.
* `RingHom.valuation_padicPrime_eq_exp_neg_normalizedVal`: this valuation is certified by an
  enclosure of `φ x` whose record has valuation component below its precision.
* `RingHom.ramificationIdx_padicPrime`: it has ramification index one over the prime of `𝓞 ℚ`
  above `p`.
-/

public section

open NumberField IsDedekindDomain

/-- **An embedding into `ℚ_[p]` gives a prime of residue degree one.** If a number field `K` embeds
into `ℚ_[p]` by `φ`, then the prime `φ.padicPrime p` of `𝓞 K`, which lies over the prime of `𝓞 ℚ`
above `p` (`RingHom.liesOver_padicPrime`), has residue degree one over it. -/
theorem RingHom.inertiaDeg_padicPrime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    [hp : Fact p.Prime] (φ : K →+* ℚ_[p]) : (φ.padicPrime p).asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  -- `φ` maps `𝓞 K` into `ℤ_[p]`; reducing modulo `p` gives a surjection `ψ : 𝓞 K → 𝔽_p`.
  let ι : 𝓞 K →+* ℤ_[p] :=
    (φ.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring p) fun x ↦
      IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        (x.isIntegral_coe.map φ.toIntAlgHom)
  let ψ : 𝓞 K →+* ZMod p := PadicInt.toZMod.comp ι
  have hψ : Function.Surjective ψ := ZMod.ringHom_surjective ψ
  -- The kernel of `ψ` is the prime of `φ`: `ι x` lies in the maximal ideal of `ℤ_[p]` exactly
  -- when `‖φ x‖ < 1`.
  have hker : RingHom.ker ψ = (φ.padicPrime p).asIdeal := Ideal.ext fun x ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
      RingHom.mem_padicPrime_iff, RingOfIntegers.coe_eq_algebraMap]
    -- `ι x`, read in `ℚ_[p]`, is `φ x` by definition: `ι` is `φ` with its codomain restricted
    -- to `PadicInt.subring p`, whose elements are those of `ℤ_[p]`
    rfl
  -- Both residue fields have `p` elements, so `p ^ f = p`.
  have hcard : Ideal.absNorm (φ.padicPrime p).asIdeal = p := by
    rw [← hker, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective hψ).toEquiv, Nat.card_zmod]
  have h := Ideal.absNorm_pow_inertiaDeg
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩).asIdeal
    (φ.padicPrime p).asIdeal
  rwa [hcard, Rat.HeightOneSpectrum.absNorm_asIdeal,
    Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, hp.out⟩,
    Nat.pow_eq_self_iff hp.out.one_lt] at h

open WithZero in
/-- **The valuation of an embedding into `ℚ_[p]` is that of its prime.** If a number field `K`
embeds into `ℚ_[p]` by `φ`, then for `x ≠ 0` the valuation of `x` at the prime `φ.padicPrime p`
is `exp (-v_p(φ x))`: the `p`-adic valuation `v_p ∘ φ` is the normalized valuation of the
prime. -/
theorem RingHom.valuation_padicPrime_eq_exp_neg_valuation {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (φ : K →+* ℚ_[p]) {x : K} (hx : x ≠ 0) :
    (φ.padicPrime p).valuation K x = exp (-(φ x).valuation) := by
  set v := φ.padicPrime p
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  -- The `p`-adic valuation of `φ y` is positive, zero or negative as the valuation of `y` at `v`
  -- is below, at or above `1`.
  have hcmp (y : K) : ‖φ y‖ ≤ 1 ↔ v.valuation K y ≤ 1 := by
    simpa using φ.norm_apply_le_norm_apply_iff p y 1
  have hnorm (y : K) (hy : y ≠ 0) : ‖φ y‖ = (p : ℝ) ^ (-(φ y).valuation) :=
    Padic.norm_eq_zpow_neg_valuation ((_root_.map_ne_zero φ).mpr hy)
  have hunit (y : K) (hy : v.valuation K y = 1) : (φ y).valuation = 0 := by
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have h₁ := (hcmp y).mpr hy.le
    have h₂ := (hcmp y⁻¹).mpr (by rw [map_inv₀, hy, inv_one])
    rw [hnorm y hy0, zpow_le_one_iff_right₀ hp1] at h₁
    rw [hnorm _ (inv_ne_zero hy0), map_inv₀, Padic.valuation_inv, neg_neg,
      zpow_le_one_iff_right₀ hp1] at h₂
    omega
  -- A uniformizer `π` of `v` has `p`-adic valuation `k > 0`, and `v_p(φ y) = -log (v y) * k`.
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact exp_ne_zero (map_zero (v.valuation K) ▸ hπ).symm
  have hk : 0 < (φ π).valuation := by
    -- `v π = exp (-1) < 1 = v 1`, so `‖φ π‖ < ‖φ 1‖ = 1`.
    have h : ‖φ π‖ < 1 := by
      have h₁ : ‖φ 1‖ ≤ ‖φ π‖ ↔ v.valuation K 1 ≤ v.valuation K π :=
        φ.norm_apply_le_norm_apply_iff p 1 π
      simpa using h₁.not.mpr (by simp [hπ, ← exp_zero])
    rw [hnorm π hπ0, zpow_lt_one_iff_right₀ hp1] at h
    omega
  have hlog (y : K) (hy : y ≠ 0) :
      (φ y).valuation = -log (v.valuation K y) * (φ π).valuation := by
    -- Write `v y = exp n`; then `v (y π ^ (-n)) = exp n * exp (-n) = 1`.
    obtain ⟨n, hn⟩ : ∃ n, v.valuation K y = exp n :=
      ⟨_, (exp_log ((Valuation.ne_zero_iff _).mpr hy)).symm⟩
    have h := hunit (y * π ^ log (v.valuation K y)) (by simp [hπ, hn, ← exp_zsmul, ← exp_add])
    rw [map_mul, map_zpow₀, Padic.valuation_mul ((_root_.map_ne_zero φ).mpr hy)
      (zpow_ne_zero _ ((_root_.map_ne_zero φ).mpr hπ0)), Padic.valuation_zpow] at h
    linarith
  -- At `p`, whose `p`-adic valuation is `1`, this forces `k = 1`.
  have hk1 : (φ π).valuation = 1 := by
    have h := hlog p (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [map_natCast, Padic.valuation_p] at h
    exact Int.eq_one_of_mul_eq_one_left hk.le h.symm
  rw [hlog x hx, hk1, mul_one, neg_neg, exp_log ((Valuation.ne_zero_iff _).mpr hx)]

open WithZero in
/-- **The valuation at the prime of an embedding, certified by an enclosure.** If a number field
`K` embeds into `ℚ_[p]` by `φ`, and the record of an enclosure `(c, N)` of `φ x` has valuation
component `v < N` (that is, `c ≠ 0` and `v = v_p(c) < N`), then the valuation of `x` at the prime
`φ.padicPrime p` is `exp (-v)`. -/
theorem RingHom.valuation_padicPrime_eq_exp_neg_normalizedVal {K : Type*} [Field K]
    [NumberField K] {p : ℕ} [Fact p.Prime] (φ : K →+* ℚ_[p]) {x : K}
    (E : TauCeti.PadicEnclosure p (φ x)) (h : E.normalizedVal < E.prec) :
    (φ.padicPrime p).valuation K x = exp (-E.normalizedVal) := by
  have hx : x ≠ 0 := (_root_.map_ne_zero φ).mp (E.normalizedVal_lt_prec_iff_valuation_lt.mp h).1
  rw [φ.valuation_padicPrime_eq_exp_neg_valuation hx, E.valuation_eq_normalizedVal h]

open WithZero in
/-- **An embedding into `ℚ_[p]` gives an unramified prime.** If a number field `K` embeds into
`ℚ_[p]` by `φ`, then the prime `φ.padicPrime p` of `𝓞 K` has ramification index one over the prime
of `𝓞 ℚ` above `p`. -/
theorem RingHom.ramificationIdx_padicPrime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    [hp : Fact p.Prime] (φ : K →+* ℚ_[p]) :
    (φ.padicPrime p).asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- The valuation of `p` at the prime is `exp (-e)`, and also `exp (-v_p(p)) = exp (-1)`.
  have h := (φ.padicPrime p).intValuation_natCast_eq_exp_neg_ramificationIdx
    (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : 𝓞 K) ≠ 0)
  have hval : (φ.padicPrime p).valuation K (algebraMap (𝓞 K) K p) = exp (-1) := by
    rw [map_natCast, φ.valuation_padicPrime_eq_exp_neg_valuation hp0, map_natCast,
      Padic.valuation_p]
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K := K), hval, exp_inj, neg_inj] at h
  rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
  omega
