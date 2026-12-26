/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.AncientKappa.Einstein
import TauCeti.Geometry.Sphere.Connected

/-!
# The round shrinking sphere as an ancient κ-solution

The shrinking round sphere in dimension at least two is complete, has positive
scalar curvature, and is noncollapsed at all scales. Its restrictions to all regular
terminal times are ancient κ-solutions with the same noncollapse constant.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Bundle.ContMDiffRiemannianMetric Manifold Metric Module
open scoped ContDiff Manifold

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = n + 1)]

local notation "gRound" => ContMDiffRiemannianMetric.ofLE (m := ∞)
  (sphereRoundMetric (E := F) (n := n)) le_top
local notation "gShrink" => ContMDiffRiemannianMetric.einsteinFlow gRound ((n : ℝ) - 1)

/-- One noncollapse constant works for the round shrinking sphere as an ancient κ-solution
up to every regular terminal time. -/
theorem exists_isAncientKappaSolution_einsteinFlow_sphereRoundMetric (hn : 2 ≤ n) :
    letI : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
    ∃ κ, ∀ T : ℝ, 2 * ((n : ℝ) - 1) * T < 1 → IsAncientKappaSolution gShrink T κ := by
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
  let : ConnectedSpace (sphere (0 : F) 1) :=
    Subtype.connectedSpace (isConnected_sphere_of_one_le (E := F) (n := n) (by omega))
  have hd : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  simpa only [finrank_euclideanSpace_fin, mul_one] using
    exists_isAncientKappaSolution_einsteinFlow_of_isConstantCurvatureTensor
      (g := gRound) isConstantCurvatureTensor_sphereRoundMetric_ofLE zero_lt_one hd

end TauCeti
