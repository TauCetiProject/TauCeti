/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Cubes of a dyadic system meeting a ball

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`, and let `ν` be a locally
finite measure that is positive on nonempty open sets and doubling. For a ball `B(x, r)` and a
level `k`, the centres of the level-`k` cubes meeting `B(x, r)` lie in the closed ball of radius
`r + C₀ δ ^ k` about `x` and are pairwise `c₀ δ ^ k`-separated.

## Main results

* `TauCeti.DyadicSystem.finite_setOfPred_cube_inter_ball_nonempty`: only finitely many level-`k`
  cubes meet `B(x, r)`.
* `TauCeti.DyadicSystem.encard_setOfPred_cube_inter_ball_nonempty_le`: their number is at most
  `D (1 + 4 (r + C₀ δ ^ k) / (c₀ δ ^ k)) ^ (log₂ D)`.
* `TauCeti.DyadicSystem.encard_setOfPred_cube_inter_ball_nonempty_le_of_le`: when `r ≤ δ ^ k`,
  their number is at most `D (1 + 4 (1 + C₀) / c₀) ^ (log₂ D)`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable (𝒟 : DyadicSystem X μ) {D : ℝ≥0}

/-- The centre of a level-`k` cube meeting `B(x, r)` lies in the closed ball of radius
`r + C₀ δ ^ k` about `x`. -/
private theorem mem_closedBall_of_cube_inter_ball_nonempty {x : X} {r : ℝ} {k : ℤ}
    {z : 𝒟.centers k} (hz : (𝒟.cube k z ∩ ball x r).Nonempty) :
    z.val ∈ closedBall x (r + 𝒟.C₀ * 𝒟.δ ^ k) :=
  mem_closedBall.2 (add_comm r _ ▸ dist_lt_add_of_nonempty_ball_inter_ball
    (hz.mono (inter_subset_inter (𝒟.cube_subset_ball k z) Subset.rfl))).le

/-- **Finitely many cubes meet a ball.** Let `𝒟` be a dyadic system and `ν` a locally finite
measure that is positive on nonempty open sets and doubling, on a space whose open sets are
measurable. Then only finitely many level-`k` cubes meet the ball `B(x, r)`. -/
theorem finite_setOfPred_cube_inter_ball_nonempty [OpensMeasurableSpace X]
    {ν : Measure X} [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure] (hD : IsDoubling ν D)
    (x : X) (r : ℝ) (k : ℤ) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.Finite :=
  hD.finite_of_le_dist_of_subset_closedBall (f := Subtype.val)
    (mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos k)) (fun _ _ _ _ hab ↦ 𝒟.le_dist_of_ne hab)
    fun _ hz ↦ 𝒟.mem_closedBall_of_cube_inter_ball_nonempty hz

/-- **Bounded number of cubes meeting a ball.** Let `𝒟` be a dyadic system and `ν` a locally
finite measure that is positive on nonempty open sets and doubling with constant `D`, on a space
whose open sets are measurable. Then the number of level-`k` cubes meeting the ball `B(x, r)` is
at most `D (1 + 4 (r + C₀ δ ^ k) / (c₀ δ ^ k)) ^ (log₂ D)`. -/
theorem encard_setOfPred_cube_inter_ball_nonempty_le [OpensMeasurableSpace X]
    {ν : Measure X} [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure] (hD : IsDoubling ν D)
    (x : X) (r : ℝ) (k : ℤ) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.encard ≤
      ENNReal.ofReal ((D : ℝ) *
        (1 + 4 * (r + 𝒟.C₀ * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k)) ^ Real.logb 2 D) :=
  hD.encard_le_of_le_dist_of_subset_closedBall (f := Subtype.val)
    (R := r + 𝒟.C₀ * 𝒟.δ ^ k) (mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos k))
    (fun _ _ _ _ hab ↦ 𝒟.le_dist_of_ne hab)
    fun _ hz ↦ 𝒟.mem_closedBall_of_cube_inter_ball_nonempty hz

/-- **Uniform bound on the number of cubes meeting a ball.** Let `𝒟` be a dyadic system and
`ν` a locally finite measure that is positive on nonempty open sets and doubling with constant
`D`, on a space whose open sets are measurable. If `r ≤ δ ^ k`, then the number of level-`k`
cubes meeting the ball `B(x, r)` is at most `D (1 + 4 (1 + C₀) / c₀) ^ (log₂ D)`. -/
theorem encard_setOfPred_cube_inter_ball_nonempty_le_of_le [OpensMeasurableSpace X]
    {ν : Measure X} [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure] (hD : IsDoubling ν D)
    (x : X) (r : ℝ) (k : ℤ) (hr : r ≤ 𝒟.δ ^ k) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.encard ≤
      ENNReal.ofReal ((D : ℝ) * (1 + 4 * (1 + 𝒟.C₀) / 𝒟.c₀) ^ Real.logb 2 D) := by
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.δ_zpow_pos k
  have hratio : 4 * ((1 + 𝒟.C₀) * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k) =
      4 * (1 + 𝒟.C₀) / 𝒟.c₀ := by
    rw [← mul_assoc, mul_div_mul_right _ _ hδk.ne']
  rw [← hratio]
  exact hD.encard_le_of_le_dist_of_subset_closedBall (f := Subtype.val)
    (R := (1 + 𝒟.C₀) * 𝒟.δ ^ k) (mul_pos 𝒟.c₀_pos hδk)
    (fun _ _ _ _ hab ↦ 𝒟.le_dist_of_ne hab) fun _ hz ↦
      closedBall_subset_closedBall (by rw [add_mul, one_mul]; linarith)
        (𝒟.mem_closedBall_of_cube_inter_ball_nonempty hz)

end TauCeti.DyadicSystem
