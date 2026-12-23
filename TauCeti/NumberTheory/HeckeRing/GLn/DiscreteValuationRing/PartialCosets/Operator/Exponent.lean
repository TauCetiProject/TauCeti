/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Operator.Basic
public import TauCeti.RepresentationTheory.Smooth.Iwahori.ParahoricShift
public import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt

import Mathlib.Order.Interval.Finset.Fin

/-!
# The exponent shift of partial minuscule Hecke sums

Adapted from the shifted eigenvalue calculation in `New.IsExponent.apply_partialHecke`,
`src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix IsLocalRing Representation
open scoped Finset WithZero

namespace HeckeRing.GLn

variable {K S V W : Type*} [Field K] [Valued K ℤᵐ⁰] [CommRing S]
  [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] {n : ℕ}

local notation "𝒪[" T "]" => Valuation.valuationSubring (Valued.v (R := T))
local notation "I₁[" T ", " d "]" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[T] T)) (TauCeti.iwahoriOne (Fin d) 𝒪[T])

variable [IsDiscreteValuationRing 𝒪[K]] {ρ : Representation S (GL (Fin n) K) V}
  [IsSmooth ρ] [CompactSpace I₁[K, n]] {hI : TauCeti.HasUnitProOrder S I₁[K, n]}
  {ξ : (𝒪[K]).valuation.dominantDiagSubmonoid (Fin n) →* S} {ψ : V →ₗ[S] W}
  {δ : Kˣ →* Sˣ} {θ : Fin n → Kˣ →* Sˣ} {ϖ : 𝒪[K]} {π : Kˣ}

/-- The exponent of a normalized torus character evaluates the shifted partial Hecke sum by the
corresponding coordinate character once the residue-cardinality factor is included. -/
theorem pow_smul_map_partialMinusculeOperator_shift
    (hψ : ρ.IsExponent I₁[K, n] hI ((𝒪[K]).valuation.dominantDiagSubmonoid (Fin n)) ξ ψ)
    (hξ : ∀ t : Fin n → Kˣ, ∀ ht : Monotone (fun i ↦ (𝒪[K]).valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        (TauCeti.normalizedTorusChar δ θ t : S))
    (hϖ : Irreducible ϖ) (hπ : algebraMap 𝒪[K] K ϖ = π)
    (hπv : Valued.v (π : K) = WithZero.exp (-1 : ℤ))
    (hδ : (Nat.card (ResidueField 𝒪[K]) : S) * (δ π : S) = 1)
    {x : V} (hx : x ∈ weightSpace (ρ.comp (integralGL 𝒪[K] K (Fin n)).subtype) 1)
    (r : Fin n) (j : ℕ) :
    (Nat.card (ResidueField 𝒪[K]) : S) ^ (n - 1 - r) •
      ψ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle r π))
        (partialMinusculeOperator 𝒪[K] ρ π (r + 1) j x)) =
      (θ r π : S) • ψ (partialMinusculeOperator 𝒪[K] ρ π (r + 1) j x) := by
  let τ (i : Fin n) := OrderDual.toDual (if (i : ℕ) < (r : ℕ) + 1 then 0 else 1 : ℕ)
  let P := (TauCeti.parahoricSubgroup τ (maximalIdeal 𝒪[K])).map
    (GeneralLinearGroup.map (algebraMap 𝒪[K] K))
  let z := partialMinusculeOperator 𝒪[K] ρ π (r + 1) j x
  have hz : ∀ g ∈ P, ρ g z = z := by
    have hz' : z ∈ weightSpace (ρ.comp P.subtype) 1 :=
      partialMinusculeOperator_apply_mem_weightSpace_parahoric hϖ hπ ρ (r + 1) j hx
    intro g hg
    simpa using (Representation.mem_weightSpace.mp hz') ⟨g, hg⟩
  have hτ : ∀ b : Fin n, b < r → τ b ≤ τ r := by
    intro b hb
    simp [τ, hb.le]
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hπle : (𝒪[K]).valuation (π : K) ≤ 1 :=
    heq.le_one_iff_le_one.mp (by
      rw [hπv, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by norm_num))
  have hπmax (u : K) (hu : (𝒪[K]).valuation u < 1) :
      (𝒪[K]).valuation u ≤ (𝒪[K]).valuation (π : K) :=
    heq.le_iff_le.mp <| by
      rw [hπv]
      exact TauCeti.lt_one_iff_le_exp_neg_one.mp (heq.lt_one_iff_lt_one.mpr hu)
  have hs := hψ.map_apply_diagGL_mulSingle_normalizedTorusChar
    (fun g hg _ ↦ hz g hg) hπle hπmax δ θ hξ r hτ
  have hc : #(Finset.univ.filter (r < ·)) = n - 1 - r := by
    rw [show Finset.univ.filter (r < ·) = Finset.Ioi r by ext i; simp, Fin.card_Ioi]
  change _ • ψ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle r π)) z) = _
  rw [hs, hc, Units.val_mul, Units.val_pow_eq_pow_val, smul_smul, mul_left_comm, ← mul_pow, hδ,
    one_pow, mul_one]

omit [IsDiscreteValuationRing 𝒪[K]] in
/-- An exponent is invariant under row additions from columns strictly to the right of the row. -/
theorem map_apply_row_unipotent
    (hψ : ρ.IsExponent I₁[K, n] hI ((𝒪[K]).valuation.dominantDiagSubmonoid (Fin n)) ξ ψ)
    {r : Fin n} {U : GL (Fin n) 𝒪[K]}
    (hU : ∀ i c : Fin n, i ≠ r ∨ c ≤ r →
      (U : Matrix (Fin n) (Fin n) 𝒪[K]) i c = (1 : Matrix (Fin n) (Fin n) 𝒪[K]) i c) (z : V) :
    ψ (ρ (GeneralLinearGroup.map (algebraMap 𝒪[K] K) U) z) = ψ z := by
  refine hψ.map_apply_of_mem ⟨U, ?_, rfl⟩ z
  apply TauCeti.mem_upperUnitriangularCongruenceSubgroup_iff.mpr
  constructor
  · intro i c hc
    have hh : i ≠ r ∨ c ≤ r := (eq_or_ne i r).elim (fun hir ↦ Or.inr (hir ▸ hc.le)) Or.inl
    simp [hU i c hh, Matrix.one_apply_ne hc.ne']
  · intro i
    have hh : i ≠ r ∨ i ≤ r := (eq_or_ne i r).elim (fun hir ↦ Or.inr hir.le) Or.inl
    simp [hU i i hh]

end HeckeRing.GLn
