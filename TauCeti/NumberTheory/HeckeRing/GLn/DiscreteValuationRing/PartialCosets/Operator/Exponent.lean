/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Operator.Basic
public import TauCeti.RepresentationTheory.Smooth.Iwahori.ParahoricShift

import Mathlib.Order.Interval.Finset.Fin

/-!
# Exponent evaluation on partial minuscule Hecke sums

For an integral-invariant vector, the partial sum at cutoff `r + 1` is fixed by the two-block
parahoric subgroup. Evaluating an Iwahori exponent on its translate by
`diagonal (Pi.mulSingle r π)` gives the torus character in coordinate `r` after multiplication by
the residue cardinality to the power `n - 1 - r`. This is the shifted-eigenvalue input to the
staged Satake recursion.

## Main results

* `Representation.IsExponent.pow_smul_map_apply_diagGL_mulSingle_partialMinusculeOperator`:
  the residue-cardinality-normalized evaluation of the translated partial sum.

Adapted from the shifted eigenvalue calculation in `New.IsExponent.apply_partialHecke`,
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix IsLocalRing HeckeRing.GLn
open scoped Finset

namespace Representation

variable {K S V W Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [CommRing S]
  [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] {n : ℕ}

local notation "𝒪ᵥ[" T "]" => Valuation.valuationSubring (Valued.v (R := T))
local notation "I₁[" T ", " d "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪ᵥ[T] T)) (TauCeti.iwahoriOne (Fin d) 𝒪ᵥ[T])

variable [IsDiscreteValuationRing 𝒪ᵥ[K]] {ρ : Representation S (GL (Fin n) K) V}
  [IsSmooth ρ] [CompactSpace I₁[K, n]] {hI : TauCeti.HasUnitProOrder S I₁[K, n]}
  {ξ : (𝒪ᵥ[K]).valuation.dominantDiagSubmonoid (Fin n) →* S} {ψ : V →ₗ[S] W}
  {δ : Kˣ →* Sˣ} {θ : Fin n → Kˣ →* Sˣ} {ϖ : 𝒪ᵥ[K]} {π : Kˣ}

/-- The exponent of a normalized torus character evaluates the shifted partial Hecke sum by the
corresponding coordinate character once the residue-cardinality factor is included. -/
theorem IsExponent.pow_smul_map_apply_diagGL_mulSingle_partialMinusculeOperator
    (hψ : ρ.IsExponent I₁[K, n] hI ((𝒪ᵥ[K]).valuation.dominantDiagSubmonoid (Fin n)) ξ ψ)
    (hξ : ∀ t : Fin n → Kˣ, ∀ ht : Monotone (fun i ↦ (𝒪ᵥ[K]).valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        (TauCeti.normalizedTorusChar δ θ t : S))
    (hϖ : Irreducible ϖ) (hπ : algebraMap 𝒪ᵥ[K] K ϖ = π)
    (hδ : (Nat.card (ResidueField 𝒪ᵥ[K]) : S) * (δ π : S) = 1)
    {x : V} (hx : x ∈ weightSpace (ρ.comp (integralGL 𝒪ᵥ[K] K (Fin n)).subtype) 1)
    (r : Fin n) (j : ℕ) :
    (Nat.card (ResidueField 𝒪ᵥ[K]) : S) ^ (n - 1 - r) •
      ψ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle r π))
        (partialMinusculeOperator 𝒪ᵥ[K] ρ π (r + 1) j x)) =
      (θ r π : S) • ψ (partialMinusculeOperator 𝒪ᵥ[K] ρ π (r + 1) j x) := by
  let τ (i : Fin n) := OrderDual.toDual (if (i : ℕ) < (r : ℕ) + 1 then 0 else 1 : ℕ)
  let P := (TauCeti.parahoricSubgroup τ (maximalIdeal 𝒪ᵥ[K])).map
    (GeneralLinearGroup.map (algebraMap 𝒪ᵥ[K] K))
  set z := partialMinusculeOperator 𝒪ᵥ[K] ρ π (r + 1) j x
  have hz : ∀ g ∈ P, ρ g z = z := by
    have hz' : z ∈ weightSpace (ρ.comp P.subtype) 1 :=
      partialMinusculeOperator_apply_mem_weightSpace_parahoric hϖ hπ ρ (r + 1) j hx
    intro g hg
    simpa using (Representation.mem_weightSpace.mp hz') ⟨g, hg⟩
  have hτ : ∀ b : Fin n, b < r → τ b ≤ τ r := by
    intro b hb
    simp [τ, hb.le]
  have hπle : (𝒪ᵥ[K]).valuation (π : K) ≤ 1 := by
    rw [← hπ]
    exact (𝒪ᵥ[K]).valuation_le_one ϖ
  have hπmax (u : K) (hu : (𝒪ᵥ[K]).valuation u < 1) :
      (𝒪ᵥ[K]).valuation u ≤ (𝒪ᵥ[K]).valuation (π : K) := by
    let a : 𝒪ᵥ[K] := ⟨u, ((𝒪ᵥ[K]).valuation_le_one_iff u).mp hu.le⟩
    have ha : a ∈ maximalIdeal 𝒪ᵥ[K] := ((𝒪ᵥ[K]).valuation_lt_one_iff a).mpr hu
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    refine ((𝒪ᵥ[K]).valuation_le_iff _ _).mpr ⟨b, ?_⟩
    rw [← hπ]
    change algebraMap 𝒪ᵥ[K] K b * algebraMap 𝒪ᵥ[K] K ϖ = algebraMap 𝒪ᵥ[K] K a
    rw [← map_mul, mul_comm b ϖ, ← hb]
  have hs := hψ.map_apply_diagGL_mulSingle_normalizedTorusChar
    (fun g hg _ ↦ hz g hg) hπle hπmax δ θ hξ r hτ
  rw [hs, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, Units.val_mul, Units.val_pow_eq_pow_val,
    smul_smul, mul_left_comm, ← mul_pow, hδ, one_pow, mul_one]

end Representation
