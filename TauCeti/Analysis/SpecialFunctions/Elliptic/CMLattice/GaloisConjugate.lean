/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod

/-!
# Galois conjugation of normalised pointed lattices

Let `(L, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`) and let
`σ : ℂ →+* ℂ` be a ring endomorphism of `ℂ`. Because `℘ (t)` is a root of the Weierstrass cubic
`4 X³ - g₂ X - g₃` and `g₂³ - 27 g₃² ≠ 0`, uniformization supplies a conjugate lattice `L'` with
invariants `σ L.g₂` and `σ L.g₃`, and any such lattice carries a half-period `t'` with
`℘[L'] t' = σ (℘[L] t)`, yielding a normalised pointed lattice `(L', t', σ a₁)`.

## Main results

* `PeriodPair.IsNormalizedPointed.exists_of_g₂_g₃`: every period pair `L'` with invariants
  `σ L.g₂` and `σ L.g₃` carries a normalised pointed datum with parameter `σ a₁`.
* `PeriodPair.IsNormalizedPointed.exists_galConjugate`: there exist a period pair `L'` and
  `t' : ℂ` with `L'.IsNormalizedPointed t' (σ a₁)`, `L'.g₂ = σ L.g₂`, and `L'.g₃ = σ L.g₃`.

## Provenance

Adapted from `New.CMLattice.exists_galConjugate_of_g₂_g₃` and `New.CMLattice.exists_galConjugate`
in `grh/src/Lib/CM/ConjugateCurve.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), stated for `PeriodPair.IsNormalizedPointed`.
-/

public section

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For a normalised pointed lattice `(L, t, a₁)` and a ring endomorphism `σ : ℂ →+* ℂ`, every
period pair `L'` with invariants `σ L.g₂` and `σ L.g₃` carries a normalised pointed datum with
parameter `σ a₁`. -/
theorem exists_of_g₂_g₃ (h : L.IsNormalizedPointed t a₁) (σ : ℂ →+* ℂ)
    {L' : PeriodPair} (hg₂ : L'.g₂ = σ L.g₂) (hg₃ : L'.g₃ = σ L.g₃) :
    ∃ t' : ℂ, L'.IsNormalizedPointed t' (σ a₁) := by
  obtain ⟨t', ht', hwp⟩ := L'.exists_weierstrassP_eq (σ (℘[L] t))
  have hcub := congrArg σ (L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem)
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, ← hwp, ← hg₂, ← hg₃] at hcub
  have hwp'_sq : ℘'[L'] t' ^ 2 = 0 := by
    rw [L'.derivWeierstrassP_sq t' ht']
    linear_combination hcub
  refine ⟨t', ht', (L'.derivWeierstrassP_eq_zero_iff t').mp (sq_eq_zero_iff.mp hwp'_sq), ?_, ?_⟩
  · simpa [hwp, map_ofNat] using hg₂.trans (congrArg σ h.g₂_eq)
  · simpa [hwp, map_ofNat] using congrArg σ h.a₁_sq

/-- For a normalised pointed lattice `(L, t, a₁)` and a ring endomorphism `σ : ℂ →+* ℂ`, there
exists a conjugate normalised pointed lattice `(L', t', σ a₁)` with invariants `σ L.g₂` and
`σ L.g₃`. -/
theorem exists_galConjugate (h : L.IsNormalizedPointed t a₁) (σ : ℂ →+* ℂ) :
    ∃ (L' : PeriodPair) (t' : ℂ), L'.IsNormalizedPointed t' (σ a₁) ∧
      L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have hΔ : (σ L.g₂) ^ 3 - 27 * (σ L.g₃) ^ 2 ≠ 0 := by
    intro h0
    apply σ.injective.ne L.weierstrassCurve_Δ_ne_zero
    rw [L.weierstrassCurve_Δ, map_zero]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination h0
  obtain ⟨L', hg₂, hg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  obtain ⟨t', ht'⟩ := h.exists_of_g₂_g₃ σ hg₂ hg₃
  exact ⟨L', t', ht', hg₂, hg₃⟩

end PeriodPair.IsNormalizedPointed
