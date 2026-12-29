/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Radial

/-!
# Examples: the transition kernels of the Bessel bridge

Over no time the Bessel bridge does not move, except at the time `1`, where its transition kernel is
the point mass at `0` whatever the starting point.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped NNReal

/-- Over no time the Bessel bridge does not move before the time `1`. -/
example (k : ℝ≥0) {s : I} (hs : s < 1) (r : ℝ≥0) :
    besselBridgeKernel k s s r = Measure.dirac r := by
  rw [besselBridgeKernel_self k hs, Kernel.id_apply]

/-- At the time `1` the kernel forgets its starting point. -/
example (k : ℝ≥0) : besselBridgeKernel k 1 1 1 = Measure.dirac 0 := by
  simp
