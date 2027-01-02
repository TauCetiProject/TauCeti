/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Evolution
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# The logarithm of a right evolution

Let `a` be a curve in the Lie algebra of a finite-dimensional real Lie group which is `C¹` at time
`s`. Its right evolution from time `s` (`TauCeti.rightEvolution`), the solution of
`g' = dR_g (a t)` with `g s = 1`, is near `1` for times near `s`, where the local logarithm
`mulInvariantLog` applies. This file computes the initial velocity of the logarithm of the
evolution.

## Main results

* `ContDiffAt.hasDerivAt_mulInvariantLog_rightEvolution`: the logarithm of the right evolution of
  `a` from time `s` has derivative `a s` at time `s`.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- **The initial velocity of the logarithm of a right evolution.** The local logarithm of the
solution of `g' = dR_g (a t)` with `g s = 1` has derivative `a s` at time `s`. The coefficient `a`
need only be `C¹` at `s`.

The logarithm takes values in `GroupLieAlgebra I G`, which is by definition the model space `E`. The
statement reads it in `E`, where the coefficient `a` and hence the derivative `a s` live. -/
theorem _root_.ContDiffAt.hasDerivAt_mulInvariantLog_rightEvolution [FiniteDimensional ℝ E]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] {a : ℝ → E} {s : ℝ}
    (ha : ContDiffAt ℝ 1 a s) :
    HasDerivAt (fun t : ℝ ↦ (show E from mulInvariantLog (I := I) (G := G)
      (rightEvolution I G a s t))) (a s) s := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ContMDiffMul I 2 G := ContMDiffMul.of_le (n := ∞) (by norm_cast)
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by norm_cast)
  -- In the chart at `1` the evolution has initial velocity `a s`, and the logarithm is the
  -- identity to first order.
  have hchart := Manifold.hasDerivAt_extChartAt_comp_curve
    (hasMFDerivAt_rightEvolution (I := I) (G := G) (s := s) (t := s)
      (by simpa only [Set.uIcc_self, Set.mem_singleton_iff, forall_eq] using ha))
  rw [rightEvolution_self] at hchart
  have h := (hasFDerivAt_mulInvariantLogChart_one (I := I) (G := G)).comp_hasDerivAt_of_eq s
    (hchart.congr_deriv (mulRightInvariantVectorField_one (I := I) (G := G) (a s)))
    (by rw [comp_apply, rightEvolution_self])
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ mulInvariantLog_eq_chart (I := I) (G := G) _)

end TauCeti
