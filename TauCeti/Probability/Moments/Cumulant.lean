/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Cumulant.Basic
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Cumulant.Recursion

/-!
# Cumulants of a real law

`MeasureTheory.Measure.cumulant` applies `TauCeti.cumulantSeq` to the raw moments of a real measure.
`MeasureTheory.Measure.cumulant_zero` and `MeasureTheory.Measure.cumulant_succ` give the initial
value and recursion.
-/

public section

noncomputable section

open Finset TauCeti

namespace MeasureTheory.Measure

/-- The cumulants of a law on `ℝ`, computed from its raw moments. For a probability law with
finite moment of order `k`, the entries through order `k` are its usual cumulants. Higher entries
may use the value zero assigned to nonintegrable moments. -/
def cumulant (P : Measure ℝ) : ℕ → ℝ :=
  cumulantSeq fun k ↦ ∫ x, x ^ k ∂P

/-- Express the cumulants of a law in terms of its moment sequence. -/
theorem cumulant_def (P : Measure ℝ) :
    cumulant P = cumulantSeq (fun k ↦ ∫ x, x ^ k ∂P) := by rfl

/-- The zeroth cumulant is zero by convention. -/
@[simp]
theorem cumulant_zero (P : Measure ℝ) : cumulant P 0 = 0 :=
  cumulantSeq_zero _

/-- Compute the next cumulant from the moments and the preceding cumulants. -/
theorem cumulant_succ (P : Measure ℝ) (n : ℕ) :
    cumulant P (n + 1) = (∫ x, x ^ (n + 1) ∂P) -
      ∑ k ∈ range n, (n.choose k : ℝ) * cumulant P (k + 1) * ∫ x, x ^ (n - k) ∂P :=
  cumulantSeq_succ (fun k ↦ ∫ x, x ^ k ∂P) n

end MeasureTheory.Measure
