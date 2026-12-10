/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Basic

/-!
# Places inducing a marked set, and the Hecke scaling exponents

Fix a prime `p` and a `p`-adic embedding `ι` of `ℂ`, so that every cyclotomic label `σ` induces a
prime `w_σ` of the host above `p` (`TauCeti.OneSidedBound.Parameters.hostPadicPrime`). For a
finite set `Λ` of primes of the host, `Φ(Λ)` is the set of labels `σ` with `w_σ ∈ Λ`. The scaling
exponent of a prime `𝔩` is `A_𝔩 = a · #{τ ∈ Φ_a | w_τ = 𝔩}`, with `a = x · b`; summed over `Λ`
it counts the a-places in `Φ(Λ)`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.placesInducing`: the labels `Φ(Λ)` inducing a prime of
  `Λ`.
* `TauCeti.OneSidedBound.AdmissibleData.heckeScalingExponent`: the exponent `A_𝔩`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.sum_heckeScalingExponent`: `∑_{𝔩 ∈ Λ} A_𝔩` is `a`
  times the number of a-places in `Φ(Λ)`.

## References

* TauCetiRoadmap, ShortGRH/CompositeThetaLiftsAndShortForms, §2.4 (c).
* The definitions follow the formal proof in the folder `grh` of
  <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC)
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`: `New.Data.placesInducing`,
  `New.Data.heckeScalingExponent` and `New.Data.sum_heckeScalingExponent` in
  `New/UpperBound/Divisibility/MarkedPrimes.lean`.
-/

public noncomputable section

open Finset IsDedekindDomain
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  {F : Type*} [NormedDivisionRing F]

local notation "E" => P.hostField (22 * D.e)

open Classical in
/-- The labels `Φ(Λ)` whose induced prime at `ι` lies in `Λ`. -/
def placesInducing (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Finset (ZMod (P.q₁ (22 * D.e)))ˣ :=
  univ.filter fun σ ↦ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ

open Classical in
/-- `Φ(Λ)` is the filter of all labels by membership of their induced prime in `Λ`. -/
theorem placesInducing_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) :
    D.placesInducing p ι Λ = univ.filter fun σ ↦ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ :=
  (rfl)

/-- A label lies in `Φ(Λ)` exactly when its induced prime lies in `Λ`. -/
@[simp] theorem mem_placesInducing {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {ι : ℂ →+* F} {Λ : Finset (HeightOneSpectrum (𝓞 E))} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ} :
    σ ∈ D.placesInducing p ι Λ ↔ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ := by
  simp [placesInducing_def]

open Classical in
/-- The scaling exponent `A_𝔩 = a · #{τ ∈ Φ_a | w_τ = 𝔩}` of a prime `𝔩`, with `a = x · b`. -/
def heckeScalingExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (l : HeightOneSpectrum (𝓞 E)) : ℕ :=
  x * D.b * #{τ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι τ = l}

open Classical in
/-- `A_𝔩` is `x · b` times the number of a-places inducing `𝔩`. -/
theorem heckeScalingExponent_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (l : HeightOneSpectrum (𝓞 E)) : D.heckeScalingExponent p ι l =
      x * D.b * #{τ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι τ = l} :=
  (rfl)

/-- The exponents `A_𝔩` over `𝔩 ∈ Λ` add up to `a` times the number of a-places in `Φ(Λ)`. -/
theorem sum_heckeScalingExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (Λ : Finset (HeightOneSpectrum (𝓞 E))) :
    ∑ l ∈ Λ, D.heckeScalingExponent p ι l = x * D.b * #(D.aPlaces ∩ D.placesInducing p ι Λ) := by
  classical
  simp only [heckeScalingExponent_def, ← mul_sum, placesInducing_def, inter_filter, inter_univ]
  congr 1
  -- The two sides differ only in their decidability instances.
  convert sum_card_fiberwise_eq_card_filter D.aPlaces Λ (P.hostPadicPrime (22 * D.e) p ι)

end TauCeti.OneSidedBound.AdmissibleData
