/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod

/-!
# Invariants of normalised pointed lattices

For a normalised pointed lattice `(Λ, t, a₁)`, the cubic equation `4 ℘(t)³ - g₂ ℘(t) - g₃ = 0`
at the point of order two `t` expresses `g₃` through `g₂` and `℘(t)`, and the normalisation
expresses `g₂` and `℘(t)` through `a₁²`. So `a₁²` determines `(g₂, g₃)`, hence the lattice `Λ`
by the classification of lattices by their invariants, and then `t` modulo `Λ`, since `℘(t)`
determines `t` up to sign modulo `Λ` and `t ≡ -t`. In particular two normalised pointed
lattices with the same `a₁²` have the same area. No complex multiplication is needed.

## Main results

* `PeriodPair.IsNormalizedPointed.a₁_sq_eq_iff_lattice_eq_and_sub_mem`: `a₁² = a₁'²` exactly
  when the lattices agree and `t ≡ t'` modulo the lattice.
* `PeriodPair.IsNormalizedPointed.covolume_eq_of_a₁_sq_eq`: equal `a₁²` give equal areas.

## Provenance

The area statement is `New.CMLattice.area_eq_of_a₁_eq` in
`grh/src/New/Derivatives/Vacuum/Scale.lean` (commit `72fead1`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean); here it is derived from the
classification of lattices by `(g₂, g₃)` and the cubic at a point of order two.
-/

public section

namespace PeriodPair.IsNormalizedPointed

variable {L L' : PeriodPair} {t t' a₁ a₁' : ℂ}

/-- For a normalised pointed lattice, `g₂ = (a₁²)² / 12 - 4`. -/
theorem g₂_eq_of_a₁ (h : L.IsNormalizedPointed t a₁) : L.g₂ = (a₁ ^ 2) ^ 2 / 12 - 4 := by
  rw [h.g₂_eq, h.a₁_sq]
  ring

/-- For a normalised pointed lattice, `g₃ = a₁² / 3 - (a₁²)³ / 216`: the cubic
`4 ℘(t)³ - g₂ ℘(t) - g₃ = 0` at the point of order two `t`, with `g₂` and `℘(t)` written
through `a₁²`. -/
theorem g₃_eq_of_a₁ (h : L.IsNormalizedPointed t a₁) :
    L.g₃ = a₁ ^ 2 / 3 - (a₁ ^ 2) ^ 3 / 216 := by
  have hc := L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem
  rw [h.g₂_eq] at hc
  rw [h.a₁_sq]
  linear_combination -hc

/-- The square `a₁²` determines the lattice and the point of order two modulo the lattice:
`a₁² = a₁'²` exactly when `Λ = Λ'` and `t - t' ∈ Λ`. -/
theorem a₁_sq_eq_iff_lattice_eq_and_sub_mem (h : L.IsNormalizedPointed t a₁)
    (h' : L'.IsNormalizedPointed t' a₁') :
    a₁ ^ 2 = a₁' ^ 2 ↔ L.lattice = L'.lattice ∧ t - t' ∈ L.lattice := by
  constructor
  · intro ha
    have hl : L.lattice = L'.lattice := lattice_eq_iff_g₂_eq_and_g₃_eq.mpr
      ⟨by rw [h.g₂_eq_of_a₁, h'.g₂_eq_of_a₁, ha], by rw [h.g₃_eq_of_a₁, h'.g₃_eq_of_a₁, ha]⟩
    have hnot : t' ∉ L.lattice := hl ▸ h'.notMem
    have hp : ℘[L] t = ℘[L] t' := by
      rw [h.a₁_sq, h'.a₁_sq, ← congrFun (weierstrassP_eq_of_lattice_eq hl) t'] at ha
      exact mul_left_cancel₀ (by norm_num : (12 : ℂ) ≠ 0) ha
    -- `t + t' ∈ Λ` also gives `t - t' ∈ Λ`, as `t'` has order two.
    exact ⟨hl, ((L.weierstrassP_eq_weierstrassP_iff h.notMem hnot).mp hp).elim id fun hs ↦
      by_contra fun hn ↦ L.add_notMem_lattice_of_sub_notMem (hl ▸ h'.two_mul_mem) hn hs⟩
  · rintro ⟨hl, ht⟩
    have hnot : t' ∉ L.lattice := hl ▸ h'.notMem
    have hp := (L.weierstrassP_eq_weierstrassP_iff h.notMem hnot).mpr (.inl ht)
    rw [h.a₁_sq, h'.a₁_sq, ← weierstrassP_eq_of_lattice_eq hl, hp]

/-- Normalised pointed lattices with the same `a₁²` have the same area. -/
theorem covolume_eq_of_a₁_sq_eq (h : L.IsNormalizedPointed t a₁)
    (h' : L'.IsNormalizedPointed t' a₁') (ha : a₁ ^ 2 = a₁' ^ 2) :
    ZLattice.covolume L.lattice = ZLattice.covolume L'.lattice := by
  rw [((h.a₁_sq_eq_iff_lattice_eq_and_sub_mem h').mp ha).1]

end PeriodPair.IsNormalizedPointed
