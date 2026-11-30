/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.DiscRealTraceGauge

/-!
# Endpoint checks for the real-trace disc kernel

At exponent one the perturbed equation has a nonzero Sobolev solution with zero imaginary
frontier trace. At exponent two the constant one leaves the kernel under the perturbation.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Examples.DiscRealTraceGauge

open TauCeti.DiscRealTraceGauge

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

example : ∃ u : RealTracePair 1, u ≠ 0 ∧ Solves 1 u ∧
    (pairValue u =ᵐ[volume.restrict (disc : Set ℂ)] fun z : ℂ ↦ (Real.exp (-2 * z.re) : ℂ)) ∧
    frontierTraceL (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) u.2.val = 0 :=
  exists_nonzero_solves_one_frontier (by norm_num)

example :
    Solves 0 (constantOne (p := 2)) ∧ ¬ Solves 1 (constantOne (p := 2)) :=
  ⟨solves_zero_constantOne, not_solves_one_constantOne⟩

end TauCeti.Examples.DiscRealTraceGauge
