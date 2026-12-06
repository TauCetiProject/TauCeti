/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Lévy–Khintchine triplets

We define `LevyTriplet` on the real line, using Mathlib's measures and Lebesgue integral.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- A real Lévy–Khintchine triplet with truncation `x * 1_{|x| ≤ 1}`
(Kallenberg, *Foundations of Modern Probability*, Corollary 7.6). The Lévy-measure
conditions are those of Klenke, *Probability Theory*, Definition 16.16. -/
@[ext]
structure LevyTriplet where
  /-- The drift coefficient for the chosen truncation. -/
  drift : ℝ
  /-- The Gaussian variance. -/
  gaussVar : ℝ≥0
  /-- The jump measure on `ℝ`. -/
  levyMeasure : Measure ℝ
  /-- The jump measure has no atom at `0`. This is independent of the moment bound:
`δ₀` satisfies the bound but not this field. -/
  measure_zero : levyMeasure {0} = 0
  /-- The jump measure integrates `min 1 (x ^ 2)`. Counting measure on the positive
integers has no atom at `0` but violates this bound. -/
  lintegral_min_lt_top : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂levyMeasure < ∞

end TauCeti
