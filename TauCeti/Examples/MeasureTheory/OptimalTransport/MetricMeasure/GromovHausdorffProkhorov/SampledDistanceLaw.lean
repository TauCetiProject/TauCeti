/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.SampledDistanceLaw

/-!
# Sampled distances of classes of measured spaces

The laws of the distances between sampled points do not separate the points of the
Gromov–Hausdorff–Prokhorov space, and they carry no information for at most one sampled point. A
random choice between two classes illustrates their convergence in random spaces.
-/

open MeasureTheory Filter TauCeti
open scoped ENNReal Topology unitInterval BoundedContinuousFunction

-- The classes of `([0, 1], δ₀)` and of a point have the same sampled laws for every number of
-- points, but they are at distance `1`.
example :
    (∀ k, (toGHPSpace I (diracProba 0)).sampledDistanceLaw k =
        (toGHPSpace Unit (diracProba ())).sampledDistanceLaw k) ∧
      edist (toGHPSpace I (diracProba 0)) (toGHPSpace Unit (diracProba ())) = 1 := by
  refine ⟨fun k ↦ ?_, by simp⟩
  simp only [ProbabilityMeasure.sampledDistanceLaw_toGHPSpace]
  refine ProbabilityMeasure.sampledDistanceLaw_eq_of_gromovProkhorovEDist_eq_zero _ _ ?_ k
  rw [diracProba_toMeasure, diracProba_toMeasure, gromovProkhorovEDist_dirac_dirac]

-- For no point and for one point, the sampled law is the point mass at the zero matrix, whatever
-- the class.
example (p : GHPSpace) {k : ℕ} (hk : k ≤ 1) :
    (p.sampledDistanceLaw k : Measure (Fin k → Fin k → ℝ)) = Measure.dirac 0 := by
  rw [p.sampledDistanceLaw_def, ProbabilityMeasure.toMeasure_sampledDistanceLaw_of_le_one hk]

-- Choose the class `p` or `q` by a random bit. If the laws of the bit converge, so do the
-- expectations of the bounded continuous functions of the sampled distances.
example (p q : GHPSpace) {P : ℕ → ProbabilityMeasure Bool} {P₀ : ProbabilityMeasure Bool}
    (hP : Tendsto P atTop (𝓝 P₀)) (k : ℕ) (g : (Fin k → Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ b, ∫ M, g M ∂((cond b p q).sampledDistanceLaw k : Measure _)
        ∂(P n : Measure Bool)) atTop
      (𝓝 (∫ b, ∫ M, g M ∂((cond b p q).sampledDistanceLaw k : Measure _)
        ∂(P₀ : Measure Bool))) :=
  continuous_of_discreteTopology.tendsto_integral_sampledDistanceLaw hP k g
