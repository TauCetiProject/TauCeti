/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Einstein

/-!
# The round shrinking sphere is noncollapsed

The round unit sphere in dimension at least two has a positive uniform full curvature norm.
Its shrinking Einstein family therefore has a uniform all-scale noncollapse constant on the
whole regular time interval. Restricting the flow to nonpositive times gives the ancient model.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 8–9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

open ContMDiffRiemannianMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = n + 1)]

local notation "gRound" => ContMDiffRiemannianMetric.ofLE (m := ∞)
  (sphereRoundMetric (E := F) (n := n)) le_top
local notation "gShrink" => ContMDiffRiemannianMetric.einsteinFlow gRound ((n : ℝ) - 1)

/-- The round shrinking sphere in dimension at least two has one positive finite noncollapse
constant for every admissible radius over its positive-scale interval. -/
theorem exists_pos_isKappaNoncollapsedOn_einsteinFlow_sphereRoundMetric (hn : 2 ≤ n) :
    letI : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧
      Manifold.IsKappaNoncollapsedOn gShrink {t | 2 * ((n : ℝ) - 1) * t < 1} κ ⊤ := by
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
  exact exists_pos_isKappaNoncollapsedOn_einsteinFlow_of_isConstantCurvatureTensor
    (g := gRound) isConstantCurvatureTensor_sphereRoundMetric_ofLE one_ne_zero
    (by rwa [finrank_euclideanSpace_fin])

end TauCeti
