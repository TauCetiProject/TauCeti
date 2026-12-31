/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Basic
import TauCeti.Basic.NNReal.NNRat

/-!
# Nonnegative rationals are dense in `[0, ∞]`

Mathlib's `ENNReal.lt_iff_exists_rat_btwn` separates two extended nonnegative reals by a rational
`q` with `0 ≤ q`, cast through `Real.toNNReal`. Here the rational is an element of `ℚ≥0`, with its
direct cast to `ℝ≥0∞`.
-/

public section

open scoped ENNReal NNReal

/-- There is a nonnegative rational strictly between any two distinct elements of `[0, ∞]`. -/
theorem ENNReal.lt_iff_exists_nnrat_btwn {a b : ℝ≥0∞} :
    a < b ↔ ∃ q : ℚ≥0, a < q ∧ (q : ℝ≥0∞) < b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, haq, hqb⟩ ↦ haq.trans hqb⟩
  obtain ⟨q, hq, haq, hqb⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
  lift q to ℚ≥0 using hq
  have hcast : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    rw [Rat.cast_nnratCast, ← NNReal.coe_nnratCast, Real.toNNReal_coe]
  rw [hcast, ENNReal.coe_nnratCast] at haq hqb
  exact ⟨q, haq, hqb⟩
