/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FrobeniusOrbit

/-!
# Orbits of a-places above an inert prime

For admissible data `D`, a prime `p` inert in the quadratic base `K = ℚ(√-d)` with odd base order
`o₀(p)`, and an a-place `τ ∈ D.aPlaces`, the a-places inducing the same prime `w_τ` or its complex
conjugate form a single orbit of length `orderOf (u(-p) ^ o₀(p))` under multiplication by
`u(-p ^ o₀(p))` (`TauCeti.OneSidedBound.AdmissibleData.exists_aPlaces_orbit`).

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_aPlaces_orbit`: the a-places inducing `w_τ` or its
  conjugate form one orbit under `u(-p) ^ o₀(p)`.

## Provenance

Adapted from `New.Data.exists_orbit_of_mem_aPlaces` in
`New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public noncomputable section

open NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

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
    rw [htrange, Set.mem_ofPred_eq, D.mem_aPlaces, D.mem_aPlaces.mp hτ, ← hmem,
      P.hostPadicPrime_eq_or_conjPlace_iff (22 * D.e) ι hp σ τ,
      ← inv_div σ τ, Subgroup.inv_mem_iff,
      ← (isOfFinOrder_of_finite (P.placeOfInt (22 * D.e) (-(p : ℤ)))).mem_powers_iff_mem_zpowers]
    exact and_congr_right fun _ ↦ exists_congr fun i ↦ by rw [eq_comm, div_eq_iff_eq_mul]

end TauCeti.OneSidedBound.AdmissibleData
