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
level `k`, the level-`k` cubes meeting `B(x, r)` are pairwise disjoint and lie in a ball about
`x`, and each contains a ball of radius `c₀ δ ^ k`.

## Main results

* `TauCeti.DyadicSystem.encard_setOfPred_cube_inter_ball_nonempty_le`: their number is at most
  `D (1 + 4 (r + C₀ δ ^ k) / (c₀ δ ^ k)) ^ (log₂ D)`.
* `TauCeti.DyadicSystem.finite_setOfPred_cube_inter_ball_nonempty`: only finitely many level-`k`
  cubes meet `B(x, r)`.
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

/-- A level-`k` cube meeting `B(x, r)` lies in the ball of radius
`c₀ δ ^ k + 3 (r + C₀ δ ^ k)` about `x`. -/
private theorem cube_subset_ball_of_cube_inter_ball_nonempty {x : X} {r : ℝ} {k : ℤ}
    {z : 𝒟.centers k} (hz : (𝒟.cube k z ∩ ball x r).Nonempty) :
    𝒟.cube k z ⊆ ball x (𝒟.c₀ * 𝒟.δ ^ k + 3 * (r + 𝒟.C₀ * 𝒟.δ ^ k)) := by
  obtain ⟨y, hyc, hyb⟩ := hz
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hyb)
  have hyz : dist z.val y < 𝒟.C₀ * 𝒟.δ ^ k :=
    mem_ball'.1 (𝒟.cube_subset_ball k z hyc)
  intro w hw
  have hwz : dist w z.val < 𝒟.C₀ * 𝒟.δ ^ k := mem_ball.1 (𝒟.cube_subset_ball k z hw)
  have hyx : dist y x < r := mem_ball.1 hyb
  have htri := dist_triangle4 w z.val y x
  have hc : 0 < 𝒟.c₀ * 𝒟.δ ^ k := mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos k)
  have hC : 0 < 𝒟.C₀ * 𝒟.δ ^ k := mul_pos 𝒟.C₀_pos (𝒟.δ_zpow_pos k)
  rw [mem_ball]
  linarith

/-- **Bounded number of cubes meeting a ball.** Let `𝒟` be a dyadic system and `ν` a locally
finite measure that is positive on nonempty open sets and doubling with constant `D`. Then the
number of level-`k` cubes meeting the ball `B(x, r)` is at most
`D (1 + 4 (r + C₀ δ ^ k) / (c₀ δ ^ k)) ^ (log₂ D)`. -/
theorem encard_setOfPred_cube_inter_ball_nonempty_le
    {ν : Measure X} [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure] (hD : IsDoubling ν D)
    (x : X) (r : ℝ) (k : ℤ) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.encard ≤
      ENNReal.ofReal ((D : ℝ) *
        (1 + 4 * (r + 𝒟.C₀ * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k)) ^ Real.logb 2 D) := by
  set S := {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  -- The cubes indexed by `S` are disjoint and lie in the ball of radius `ρ + 3 R` about `x`.
  set R := r + 𝒟.C₀ * 𝒟.δ ^ k
  set ρ := 𝒟.c₀ * 𝒟.δ ^ k
  have hρ : 0 < ρ := mul_pos 𝒟.c₀_pos (𝒟.δ_zpow_pos k)
  set C := ENNReal.ofReal ((D : ℝ) * (1 + 4 * R / ρ) ^ Real.logb 2 D)
  have hdisj : Pairwise (Function.onFun Disjoint fun z : S ↦ 𝒟.cube k z) := fun z w hzw ↦
    𝒟.pairwiseDisjoint_cube k fun h ↦ hzw (Subtype.ext h)
  have hsub : ⋃ z : S, 𝒟.cube k z ⊆ ball x (ρ + 3 * R) :=
    iUnion_subset fun z ↦ 𝒟.cube_subset_ball_of_cube_inter_ball_nonempty z.property
  obtain ⟨y, -, hy⟩ := hz₀
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 hy)
  have hR : 0 ≤ R := by
    have := 𝒟.C₀_pos
    have := 𝒟.δ_zpow_pos k
    nlinarith
  -- Each cube contains `B(z, ρ)`, whose measure is at least that of `B(x, ρ + 3 R)` over `C`.
  have hratio : (ρ + 3 * R + R) / ρ = 1 + 4 * R / ρ := by field_simp; ring
  have hle (z : S) : ν (ball x (ρ + 3 * R)) ≤ C * ν (𝒟.cube k z) := by
    have hz : z.val.val ∈ closedBall x R :=
      𝒟.mem_closedBall_of_cube_inter_ball_nonempty z.property
    have h := hD.measure_ball_le_mul_div_rpow_logb_mul z.val.val hρ
      (by linarith : ρ ≤ ρ + 3 * R + R)
    rw [hratio] at h
    refine ((measure_mono (ball_subset_ball'
      (by linarith [mem_closedBall'.1 hz]))).trans h).trans ?_
    gcongr
    exact 𝒟.ball_subset_cube k z
  have key : S.encard * ν (ball x (ρ + 3 * R)) ≤ C * ν (ball x (ρ + 3 * R)) :=
    calc S.encard * ν (ball x (ρ + 3 * R)) = ∑' _ : S, ν (ball x (ρ + 3 * R)) := by
          rw [ENNReal.tsum_const, ENat.card_coe_set_eq]
      _ ≤ ∑' z : S, C * ν (𝒟.cube k z) := tsum_le_tsum hle
      _ = C * ∑' z : S, ν (𝒟.cube k z) := ENNReal.tsum_mul_left
      _ ≤ C * ν (ball x (ρ + 3 * R)) := by
          gcongr
          exact (tsum_meas_le_meas_iUnion_of_disjoint ν (fun _ ↦ 𝒟.measurableSet_cube k _)
            hdisj).trans (measure_mono hsub)
  have hA : 0 < ρ + 3 * R := by
    have := dist_nonneg.trans_lt (mem_ball.1 hy)
    have := 𝒟.C₀_pos
    have := 𝒟.δ_zpow_pos k
    nlinarith
  exact (ENNReal.mul_le_mul_iff_left (measure_ball_pos ν x hA).ne'
    (hD.measure_ball_ne_top x _)).1 key

/-- **Finitely many cubes meet a ball.** Let `𝒟` be a dyadic system and `ν` a locally finite
measure that is positive on nonempty open sets and doubling. Then only finitely many level-`k`
cubes meet the ball `B(x, r)`. -/
theorem finite_setOfPred_cube_inter_ball_nonempty
    {ν : Measure X} [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure] (hD : IsDoubling ν D)
    (x : X) (r : ℝ) (k : ℤ) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.Finite :=
  encard_lt_top_iff.1 <| ENat.toENNReal_lt_top.1 <|
    (𝒟.encard_setOfPred_cube_inter_ball_nonempty_le hD x r k).trans_lt ENNReal.ofReal_lt_top

/-- **Uniform bound on the number of cubes meeting a ball.** Let `𝒟` be a dyadic system and
`ν` a locally finite measure that is positive on nonempty open sets and doubling with constant
`D`. If `r ≤ δ ^ k`, then the number of level-`k` cubes meeting the ball `B(x, r)` is at most
`D (1 + 4 (1 + C₀) / c₀) ^ (log₂ D)`. -/
theorem encard_setOfPred_cube_inter_ball_nonempty_le_of_le
    {ν : Measure X} [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure] (hD : IsDoubling ν D)
    (x : X) (r : ℝ) (k : ℤ) (hr : r ≤ 𝒟.δ ^ k) :
    {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty}.encard ≤
      ENNReal.ofReal ((D : ℝ) * (1 + 4 * (1 + 𝒟.C₀) / 𝒟.c₀) ^ Real.logb 2 D) := by
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.δ_zpow_pos k
  have hratio : (𝒟.δ ^ k + 𝒟.C₀ * 𝒟.δ ^ k) / (𝒟.c₀ * 𝒟.δ ^ k) = (1 + 𝒟.C₀) / 𝒟.c₀ := by
    rw [show 𝒟.δ ^ k + 𝒟.C₀ * 𝒟.δ ^ k = (1 + 𝒟.C₀) * 𝒟.δ ^ k by ring,
      mul_div_mul_right _ _ hδk.ne']
  have hsub : {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x r).Nonempty} ⊆
      {z : 𝒟.centers k | (𝒟.cube k z ∩ ball x (𝒟.δ ^ k)).Nonempty} := by
    rintro z ⟨y, hyc, hyb⟩
    exact ⟨y, hyc, ball_subset_ball hr hyb⟩
  have h := 𝒟.encard_setOfPred_cube_inter_ball_nonempty_le hD x (𝒟.δ ^ k) k
  rw [mul_div_assoc, hratio, ← mul_div_assoc] at h
  exact (ENat.toENNReal_mono (encard_le_encard hsub)).trans h

end TauCeti.DyadicSystem
