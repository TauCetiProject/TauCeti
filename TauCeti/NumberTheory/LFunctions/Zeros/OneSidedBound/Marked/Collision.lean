/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.ScalingExponent
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Collision.Basic

/-!
# A full mark leaves no collisions among its non-inducing places

Fix a prime `p` and a `p`-adic embedding `ι` of `ℂ`, so that each cyclotomic label induces a prime
of the host above `p` (`TauCeti.OneSidedBound.Parameters.hostPadicPrime`). For a full mark `Λ`
(`TauCeti.OneSidedBound.AdmissibleData.IsFullMark`) every a-place induces a prime of `Λ` or the
conjugate of one. A collision outside the labels `Φ(Λ)` inducing a prime of `Λ`
(`TauCeti.OneSidedBound.AdmissibleData.placesInducing`) would pair a label `τ ∉ Φ(Λ)` with its
signed partner `u(-p ^ e) τ`, both a-places outside `Φ(Λ)`. Since `τ ∉ Φ(Λ)`, a full mark puts the
conjugate of its induced prime in `Λ`; multiplying by `-p ^ e` with `e` odd conjugates that prime,
so the partner induces a prime of `Λ` and lies in `Φ(Λ)`, a contradiction. Hence the collision sum
outside `Φ(Λ)` vanishes.

This is the vanishing that lets the a-place surplus at the inducing places pay for the whole
divisibility budget at an exceptional prime; it feeds the valuation estimate of a chain of theta
lifts on the image of the scaled Hecke operators of a full mark.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsFullMark.collisionSum_placesInducing_eq_zero`

## Provenance

Adapted from grh-lean (<https://github.com/lsernau/grh-lean> at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean`, declaration
`New.Data.IsFullMark.collisionSum_placesInducing_eq_zero`.
-/

public section

open Finset IsDedekindDomain
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
  {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}

/-- A full mark `Λ` leaves no collisions among the labels that do not induce a prime of `Λ`: the
collision sum outside `Φ(Λ)` (`placesInducing`) is zero. A collision `(τ, e)` has `e` odd and both
`τ` and its signed partner `u(-p ^ e) τ` long-row places outside `Φ(Λ)`; the full mark then puts
the conjugate of `τ`'s induced prime in `Λ`, and signed multiplication conjugates it, so the
partner induces a prime of `Λ` — a contradiction. -/
theorem IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark p ι Λ) :
    D.collisionSum p (D.placesInducing p ι Λ) = 0 := by
  refine collisionSum_eq_zero_of_forall_not_isCollision fun τ e hc ↦ ?_
  obtain ⟨-, hτ, hpartner⟩ := isCollision_iff.1 hc
  obtain ⟨h_aPlace, h_notMem⟩ := mem_sdiff.1 hτ
  simp only [mem_placesInducing] at h_notMem
  -- As `τ ∉ Φ(Λ)`, its induced prime is not in `Λ`, so the full mark puts the conjugate in `Λ`.
  have h_conj : (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace ∈ Λ :=
    (h.mem_or_conjPlace_mem τ h_aPlace).resolve_left h_notMem
  -- The signed partner `u(-p ^ e) τ` then induces a prime of `Λ`, so it lies in `Φ(Λ)`.
  have h_partner_mem : P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ ∈ D.placesInducing p ι Λ := by
    rw [mem_placesInducing, P.hostPadicPrime_placeOfInt_neg_pow_mul_eq_conjPlace (22 * D.e) ι τ
      h.isExceptional.legendreSym_eq_neg_one (IsCollision.odd hc)]
    exact h_conj
  exact (mem_sdiff.1 hpartner).2 h_partner_mem

end TauCeti.OneSidedBound.AdmissibleData
