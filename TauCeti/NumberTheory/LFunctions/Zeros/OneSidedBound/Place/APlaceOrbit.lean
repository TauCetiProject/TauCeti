/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime

import TauCeti.Data.Finset.Card
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FrobeniusOrbit

/-!
# Orbits of a-places above an inert prime

For admissible data `D`, a prime `p` inert in the quadratic base `K = ℚ(√-d)` with odd base order
`o₀(p)`, and an a-place `τ ∈ D.aPlaces`, the a-places inducing the same prime `w_τ` or its complex
conjugate form a single orbit of length `orderOf (u(-p) ^ o₀(p))` under multiplication by
`u(-p ^ o₀(p))` (`TauCeti.OneSidedBound.AdmissibleData.exists_aPlaces_orbit`). This multiplication
exchanges the a-places inducing a prime with those inducing its conjugate, so there are as many of
the one as of the other.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_aPlaces_orbit`: the a-places inducing `w_τ` or its
  conjugate form one orbit under `u(-p) ^ o₀(p)`.
* `TauCeti.OneSidedBound.AdmissibleData.mul_placeOfInt_neg_pow_mem_aPlaces_iff`: multiplication by
  `u(-p ^ o₀(p))` preserves the a-places.
* `TauCeti.OneSidedBound.AdmissibleData.card_filter_hostPadicPrime_conjPlace`: as many a-places
  induce a prime as induce its conjugate.

## Provenance

Adapted from `New.Data.exists_orbit_of_mem_aPlaces` in
`New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- If the base order `o₀(p)` is odd, multiplication by the signed label `u(-p ^ o₀(p))` preserves
the a-places, as this label reduces to `1` modulo `q₀`. -/
theorem mul_placeOfInt_neg_pow_mem_aPlaces_iff (D : AdmissibleData P vacuumBound x) {p : ℕ}
    (ho₀ : Odd (P.o₀ p)) (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    σ * P.placeOfInt (22 * D.e) (-((p : ℤ) ^ P.o₀ p)) ∈ D.aPlaces ↔ σ ∈ D.aPlaces := by
  have h : ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e))
      (P.placeOfInt (22 * D.e) (-((p : ℤ) ^ P.o₀ p))) = 1 := by
    rw [P.placeOfInt_neg_pow _ _ ho₀, map_pow, P.o₀_eq_orderOf_unitsMap_placeOfInt (22 * D.e),
      pow_orderOf_eq_one]
  rw [D.mem_aPlaces, D.mem_aPlaces, map_mul, h, mul_one]

open Classical in
/-- Let `p` be inert in `K` with `o₀(p)` odd. Then as many a-places induce a prime `l` as induce its
conjugate: multiplication by the signed label `u(-p ^ o₀(p))` exchanges them. -/
theorem card_filter_hostPadicPrime_conjPlace (D : AdmissibleData P vacuumBound x) {F : Type*}
    [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (hp : legendreSym P.d p = -1) (ho₀ : Odd (P.o₀ p))
    (l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))) :
    #{σ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι σ = l.conjPlace} =
      #{σ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι σ = l} := by
  rw [← Finset.card_filter_mul_right_eq (D.mul_placeOfInt_neg_pow_mem_aPlaces_iff ho₀)
    fun σ ↦ P.hostPadicPrime (22 * D.e) p ι σ = l]
  simp_rw [mul_comm _ (P.placeOfInt _ _),
    P.hostPadicPrime_placeOfInt_neg_pow_mul_eq_conjPlace _ ι _ hp ho₀,
    Function.Involutive.eq_iff conjPlace_conjPlace]

/-- **Orbit of a-places above an inert prime.** Let `p` be inert in `K` with `o₀(p)` odd, and let
`τ ∈ D.aPlaces`. Let `N` be the order of `u(-p) ^ o₀(p)`. Then there is an injective map
`t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ` starting at `τ`, advancing by `u(-p ^ o₀(p))`, whose
range consists precisely of the a-places inducing `w_τ` or its conjugate. -/
theorem exists_aPlaces_orbit (D : AdmissibleData P vacuumBound x) {F : Type*}
    [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (hp : legendreSym P.d p = -1) (ho₀ : Odd (P.o₀ p))
    {τ : (ZMod (P.q₁ (22 * D.e)))ˣ} (hτ : τ ∈ D.aPlaces) :
    let N := orderOf (P.placeOfInt (22 * D.e) (-(p : ℤ)) ^ P.o₀ p)
    ∃ t : ZMod N → (ZMod (P.q₁ (22 * D.e)))ˣ,
      t 0 = τ ∧ Function.Injective t ∧
      (∀ i : ZMod N, t (i + 1) = P.placeOfInt (22 * D.e) (-((p : ℤ) ^ P.o₀ p)) * t i) ∧
      ∀ σ : (ZMod (P.q₁ (22 * D.e)))ˣ,
        σ ∈ Set.range t ↔
          σ ∈ D.aPlaces ∧
            (P.hostPadicPrime (22 * D.e) p ι σ = P.hostPadicPrime (22 * D.e) p ι τ ∨
              P.hostPadicPrime (22 * D.e) p ι σ =
                (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace) := by
  let Q := (P.hostPadicPrime (22 * D.e) p ι τ).asIdeal
  let w := InfinitePlace.mk (P.hostField (22 * D.e)).val.toRingHom
  have hw : w.IsRamified ℚ := InfinitePlace.isRamified_of_isTotallyComplex ℚ w
  have hord := P.exists_signedFrobenius_fiber_cycle (s := 22 * D.e) Q hp τ w hw
  dsimp only at hord
  rw [← P.o₀_eq_orderOf_unitsMap_placeOfInt (22 * D.e) p] at hord
  obtain ⟨t, ht0, htinj, htsucc, htrange⟩ := hord
  refine ⟨t, ht0, htinj, ?_, ?_⟩
  · intro i
    rw [htsucc i, P.placeOfInt_neg_pow (22 * D.e) (p : ℤ) ho₀]
  · intro σ
    have hmem := P.mem_zpowers_placeOfInt_neg_iff Q hp w hw (τ / σ)
    dsimp only at hmem
    -- Unfold the signed-Frobenius orbit range to "`σ` is an a-place and `τ / σ` lies in the
    -- integer-power subgroup generated by `u(-p)`".
    rw [htrange, Set.mem_ofPred_eq, D.mem_aPlaces, D.mem_aPlaces.mp hτ, ← hmem]
    -- Rephrase the induced-prime condition on `τ / σ` as "`σ` induces `w_τ` or its conjugate".
    rw [P.hostPadicPrime_eq_or_conjPlace_iff (22 * D.e) ι hp σ τ]
    -- Pass from `τ / σ ∈ zpowers (u(-p))` to `σ / τ ∈ powers (u(-p))`: invert inside the
    -- finite-order subgroup, then replace integer powers by natural-number powers.
    rw [← inv_div σ τ, Subgroup.inv_mem_iff,
      ← (isOfFinOrder_of_finite (P.placeOfInt (22 * D.e) (-(p : ℤ)))).mem_powers_iff_mem_zpowers]
    -- The remaining `σ / τ = u(-p) ^ i` matches the orbit step `σ = u(-p) ^ i * τ`.
    exact and_congr_right fun _ ↦ exists_congr fun i ↦ by rw [eq_comm, div_eq_iff_eq_mul]

end TauCeti.OneSidedBound.AdmissibleData
