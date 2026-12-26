/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder
public import TauCeti.Geometry.RicciFlow.Einstein

/-!
# The shrinking cylinder as a translated Einstein flow

Shifting the round Einstein flow so its positive-scale interval ends at time one
identifies its cylinder with the shrinking-cylinder metric.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Metric Module
open scoped ContDiff Manifold

namespace TauCeti

/-- For positive Einstein constant `c`, the shift `(2 * c)⁻¹ - 1` moves the end of the
positive-scale interval to time one. -/
theorem einsteinFlow_shiftedTime_lt_one_iff {c : ℝ} (hc : 0 < c) (t : ℝ) :
    2 * c * (t + ((2 * c)⁻¹ - 1)) < 1 ↔ t < 1 := by
  have hd : 0 < 2 * c := by positivity
  have hscale : 2 * c * (t + ((2 * c)⁻¹ - 1)) = 2 * c * (t - 1) + 1 := by
    field_simp; ring
  rw [hscale, add_lt_iff_neg_right, ← mul_zero (2 * c), mul_lt_mul_iff_right₀ hd, sub_neg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "c" => ((n : ℝ) - 1)

/-- At all times, the shrinking-cylinder metric is the cylinder over the round Einstein
flow translated by `(2 * (n - 1))⁻¹ - 1`. Both definitions use the round cylinder at and
after extinction. -/
theorem shrinkingCylinderMetric_eq_einsteinFlow_cylinder (hn : 2 ≤ n) (t : ℝ) :
    shrinkingCylinderMetric (E := E) hn t =
      (((sphereRoundMetric (E := E) (n := n)).ofLE le_top).einsteinFlow c
        (t + ((2 * c)⁻¹ - 1))).cylinder := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
  have ht' := einsteinFlow_shiftedTime_lt_one_iff (sub_pos.mpr hn') t
  by_cases ht : t < 1
  · rw [shrinkingCylinderMetric_eq_rescale_cylinder hn ht,
      ContMDiffRiemannianMetric.einsteinFlow_of_lt (ht'.2 ht)]
    congr 1
    ext x v w
    simp only [ContMDiffRiemannianMetric.rescale_inner]
    congr 1
    field_simp; ring
  · rw [shrinkingCylinderMetric_of_one_le hn (le_of_not_gt ht),
      ContMDiffRiemannianMetric.einsteinFlow_of_le (le_of_not_gt (mt ht'.1 ht))]

end TauCeti
