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

At a nonzero half-period, the cubic equation for the Weierstrass function expresses `g₃`
in terms of `g₂` and the value of `℘`. After normalisation, both invariants are determined
by `a₁²`. This determines the period lattice and the marked class, and in particular the
area used in normalising theta functions. No complex multiplication hypothesis is needed.

The area statement is `New.CMLattice.area_eq_of_a₁_eq` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Vacuum/Scale.lean).
Here it follows from the classical classification by `(g₂, g₃)` and the half-period cubic.
-/

public section

namespace PeriodPair.IsNormalizedPointed

variable {L L' : PeriodPair} {t t' a₁ a₁' : ℂ}

/-- The invariant `g₂` in terms of the normalised pointed parameter. -/
theorem g₂_eq_of_a₁ (h : L.IsNormalizedPointed t a₁) : L.g₂ = (a₁ ^ 2) ^ 2 / 12 - 4 := by
  rw [h.g₂_eq, h.a₁_sq]
  ring

/-- The invariant `g₃` in terms of the normalised pointed parameter. -/
theorem g₃_eq_of_a₁ (h : L.IsNormalizedPointed t a₁) :
    L.g₃ = a₁ ^ 2 / 3 - (a₁ ^ 2) ^ 3 / 216 := by
  have hc := L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem
  rw [h.g₂_eq] at hc
  rw [h.a₁_sq]
  linear_combination -hc

/-- The square of the normalised parameter determines exactly the period lattice and the
marked class in its quotient, independently of the chosen period basis and sign of `a₁`. -/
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
    refine ⟨hl, ((L.weierstrassP_eq_weierstrassP_iff h.notMem hnot).mp hp).elim id ?_⟩
    intro hs
    have ht' : 2 * t' ∈ L.lattice := hl ▸ h'.two_mul_mem
    simpa [two_mul, sub_add_eq_sub_sub] using sub_mem hs ht'
  · rintro ⟨hl, ht⟩
    have hnot : t' ∉ L.lattice := hl ▸ h'.notMem
    have hp := (L.weierstrassP_eq_weierstrassP_iff h.notMem hnot).mpr (.inl ht)
    rw [h.a₁_sq, h'.a₁_sq, ← weierstrassP_eq_of_lattice_eq hl, hp]

/-- Normalised pointed lattices with the same squared parameter have equal area. -/
theorem covolume_eq_of_a₁_sq_eq (h : L.IsNormalizedPointed t a₁)
    (h' : L'.IsNormalizedPointed t' a₁') (ha : a₁ ^ 2 = a₁' ^ 2) :
    ZLattice.covolume L.lattice = ZLattice.covolume L'.lattice := by
  exact congrArg (fun Λ : Submodule ℤ ℂ ↦ ZLattice.covolume Λ)
    ((h.a₁_sq_eq_iff_lattice_eq_and_sub_mem h').mp ha).1

end PeriodPair.IsNormalizedPointed
