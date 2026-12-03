/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents

/-!
# Natural partial quotients

The partial denominators of `GenContFract.of` give natural digits `TauCeti.partQuot`.
Before termination these digits are positive and express `ξ.convDen 1` and the recurrence
for `Real.convDen`. For irrational inputs, `Irrational.not_of_terminatedAt` supplies the
nontermination hypotheses at every index.
-/

public section

open GenContFract
open GenContFract (of)

namespace TauCeti

/-- The partial quotient `aₖ₊₁` of `ξ`, or zero if the expansion has terminated at `k`. -/
noncomputable def partQuot (ξ : ℝ) (k : ℕ) : ℕ :=
  ⌊((of ξ).partDens.get? k).getD 0⌋₊

/-- `partQuot` is the natural floor of the partial denominator, with zero as the default. -/
theorem partQuot_eq_floor_partDen (ξ : ℝ) (k : ℕ) :
    partQuot ξ k = ⌊((of ξ).partDens.get? k).getD 0⌋₊ := (rfl)

variable {ξ : ℝ} {k : ℕ}

/-- Before termination, the partial denominator at `k` is the natural digit `partQuot ξ k`. -/
theorem partDens_get?_eq_some_partQuot_of_not_terminatedAt (h : ¬(of ξ).TerminatedAt k) :
    (of ξ).partDens.get? k = some (partQuot ξ k : ℝ) := by
  obtain ⟨a, ha⟩ := exists_nat_partDens_get?_eq h
  have hdigit : partQuot ξ k = a := by
    simp only [partQuot_eq_floor_partDen, ha, Option.getD_some, Nat.floor_natCast]
  rw [hdigit, ha]

/-- If the digit at `k + 1` exists, then `qₖ₊₂ = aₖ₊₂ qₖ₊₁ + qₖ`. -/
theorem convDen_add_two_eq (h : ¬(of ξ).TerminatedAt (k + 1)) :
    ξ.convDen (k + 2) = partQuot ξ (k + 1) * ξ.convDen (k + 1) + ξ.convDen k :=
  Real.convDen_add_two (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)

/-- If the first partial quotient exists, it equals the denominator `ξ.convDen 1`. -/
theorem convDen_one_eq_partQuot (h : ¬(of ξ).TerminatedAt 0) : ξ.convDen 1 = partQuot ξ 0 :=
  Real.convDen_one (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)

/-- The digit `partQuot ξ k` vanishes exactly when the expansion has terminated at `k`. -/
@[simp]
theorem partQuot_eq_zero_iff : partQuot ξ k = 0 ↔ (of ξ).TerminatedAt k := by
  constructor
  · intro hzero
    by_contra h
    have hcast : (1 : ℝ) ≤ partQuot ξ k :=
      of_one_le_get?_partDen (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)
    exact Nat.one_le_cast_iff_ne_zero.mp hcast hzero
  · intro h
    simp only [partQuot_eq_floor_partDen, terminatedAt_iff_partDen_none.mp h,
      Option.getD_none, Nat.floor_zero]

/-- The digit `partQuot ξ k` is at least one if the expansion has not terminated at `k`. -/
theorem one_le_partQuot (h : ¬(of ξ).TerminatedAt k) : 1 ≤ partQuot ξ k :=
  Nat.one_le_iff_ne_zero.mpr (mt partQuot_eq_zero_iff.mp h)

end TauCeti
