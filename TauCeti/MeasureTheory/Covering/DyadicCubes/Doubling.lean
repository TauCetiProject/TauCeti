/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Dyadic cubes and doubling measures

Let `𝒟` be a dyadic system with parameters `δ`, `c₀` and `C₀` on a space with a measure `ν` that is
doubling with constant `D`. The cube of level `k` with centre `z` contains `B(z, c₀ δᵏ)` and lies in
`B(z, C₀ δᵏ)`. Hence the cube and its outer ball have comparable measure, and the measure of a cube
bounds the measure of its parent, and of the cube of each coarser level that it meets, up to a
constant that depends only on `D`, `δ`, `c₀`, `C₀` and the difference of the levels.

These comparisons hold for every doubling measure `ν`, which need not be the measure `μ` of
the system.

## Main results

* `TauCeti.IsDoubling.measure_ball_le_mul_measure_cube`: if `ν` is doubling with constant `D`, the
  outer ball of a cube has at most `D (C₀ / c₀) ^ (log₂ D)` times the measure of the cube.
* `TauCeti.DyadicSystem.measure_cube_le_of_inter_nonempty`: if `ν` is doubling with constant `D`,
  `k ≤ l`, and the cube `Q` of level `l` meets the cube `R` of level `k`, then
  `ν(R) ≤ D (2 C₀ / (c₀ δ ^ (l - k))) ^ (log₂ D) ν(Q)`.
* `TauCeti.DyadicSystem.measure_cube_parent_le`: if `ν` is doubling with constant `D`, then the
  parent `R` of a cube `Q` satisfies `ν(R) ≤ D (2 C₀ / (c₀ δ)) ^ (log₂ D) ν(Q)`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
-/

public section

open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}

/-- **A cube and its outer ball have comparable measure.** If `ν` is doubling with constant `D`,
the ball `B(z, C₀ δ ^ k)` around a cube of level `k` with centre `z` has at most
`D (C₀ / c₀) ^ (log₂ D)` times the measure of the cube. -/
theorem IsDoubling.measure_ball_le_mul_measure_cube {D : ℝ≥0}
    (hD : IsDoubling ν D) (𝒟 : DyadicSystem X μ) (k : ℤ) (z : 𝒟.centers k) :
    ν (ball z.val (𝒟.C₀ * 𝒟.δ ^ k)) ≤
      ENNReal.ofReal ((D : ℝ) * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D) * ν (𝒟.cube k z) := by
  have hδk : 0 < 𝒟.δ ^ k := 𝒟.δ_zpow_pos k
  have h := hD.measure_ball_le_mul_div_rpow_logb_mul z.val (mul_pos 𝒟.c₀_pos hδk)
    (mul_le_mul_of_nonneg_right 𝒟.c₀_le_C₀ hδk.le)
  rw [mul_div_mul_right _ _ hδk.ne'] at h
  exact h.trans (by gcongr; exact 𝒟.ball_subset_cube k z)

end TauCeti

namespace TauCeti.DyadicSystem

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  (𝒟 : DyadicSystem X μ) {D : ℝ≥0}

/-- The enclosing closed ball about any point of a cube has comparable measure. -/
theorem measure_closedBall_le_mul_measure_cube (hD : IsDoubling ν D) {k : ℤ}
    {z : 𝒟.centers k} {x : X} (hx : x ∈ 𝒟.cube k z) :
    ν (closedBall x (2 * 𝒟.C₀ * 𝒟.δ ^ k)) ≤
      (D ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)) * ν (𝒟.cube k z) := by
  have hsub : closedBall x (2 * 𝒟.C₀ * 𝒟.δ ^ k) ⊆ ball z.val (2 ^ 2 * (𝒟.C₀ * 𝒟.δ ^ k)) := by
    intro y hy
    rw [mem_ball]
    linarith [dist_triangle y x z.val, mem_closedBall.1 hy,
      mem_ball.1 (𝒟.cube_subset_ball k z hx), mul_pos 𝒟.C₀_pos (𝒟.δ_zpow_pos k)]
  rw [mul_assoc (a := (D : ℝ≥0∞) ^ 2)]
  exact (measure_mono hsub).trans ((hD.measure_ball_two_pow_mul_le _ _ 2).trans
    (mul_le_mul_right (hD.measure_ball_le_mul_measure_cube 𝒟 k z) _))

/-- In infinite measure the measures of the ancestors of every point tend to infinity. -/
theorem tendsto_measure_cube_atBot (hD : IsDoubling ν D) (hν : ν univ = ∞) (x : X) :
    Tendsto (fun k ↦ ν (𝒟.cube k (𝒟.centerOf k x))) atBot (𝓝 ∞) := by
  let Q := fun k ↦ 𝒟.cube k (𝒟.centerOf k x)
  have hQ : Antitone Q := fun _ _ h ↦ 𝒟.cube_centerOf_subset_cube_centerOf h x
  suffices ν (⋃ k, Q k) = ∞ by
    rw [← this]
    exact tendsto_measure_iUnion_atBot hQ
  let B := fun k : ℤ ↦ closedBall x (2 * 𝒟.C₀ * 𝒟.δ ^ k)
  have hC := mul_pos two_pos 𝒟.C₀_pos
  have hB : Antitone B := fun _ _ h ↦ closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ 𝒟.δ_pos 𝒟.δ_lt_one.le h) hC.le)
  have hU : (⋃ k, B k) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨k, hk⟩ := (𝒟.tendsto_δ_zpow_atBot_atTop.eventually
      (eventually_ge_atTop (dist y x / (2 * 𝒟.C₀)))).exists
    exact mem_iUnion.2 ⟨k, mem_closedBall.2 ((div_le_iff₀' hC).1 hk)⟩
  by_contra hfin
  let A : ℝ≥0∞ := D ^ 2 * ENNReal.ofReal (D * (𝒟.C₀ / 𝒟.c₀) ^ Real.logb 2 D)
  have hA : A ≠ ∞ := by unfold A; finiteness
  refine (ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hfin) ?_ : ν univ ≠ ∞) hν
  rw [← hU, hB.measure_iUnion]
  exact iSup_le fun k ↦ (𝒟.measure_closedBall_le_mul_measure_cube hD
    (𝒟.mem_cube_centerOf k x)).trans (mul_le_mul_right (measure_mono (subset_iUnion Q k)) _)

/-- Let `ν` be doubling with constant `D`, and let `k ≤ l`. If a cube `Q` of level `l` meets a cube
`R` of level `k`, then `ν(R) ≤ D (2 C₀ / (c₀ δ ^ (l - k))) ^ (log₂ D) ν(Q)`. -/
theorem measure_cube_le_of_inter_nonempty (hD : IsDoubling ν D) {k l : ℤ} (hkl : k ≤ l)
    {w : 𝒟.centers l} {z : 𝒟.centers k} (h : (𝒟.cube l w ∩ 𝒟.cube k z).Nonempty) :
    ν (𝒟.cube k z) ≤
      ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ ^ (l - k))) ^ Real.logb 2 D) *
        ν (𝒟.cube l w) := by
  have hc₀ := 𝒟.c₀_pos
  have hδ := 𝒟.δ_pos
  -- By nestedness `w ∈ R`, so `B(w, c₀ δ ^ l) ⊆ Q` and `R ⊆ B(w, 2 C₀ δ ^ k)`.
  have hsub : 𝒟.cube k z ⊆ ball w.val (2 * 𝒟.C₀ * 𝒟.δ ^ k) := 𝒟.cube_subset_ball_of_mem <|
    (𝒟.cube_subset_or_disjoint hkl w z).resolve_right (not_disjoint_iff_nonempty_inter.2 h)
      (𝒟.center_mem_cube l w)
  have hle : 𝒟.c₀ * 𝒟.δ ^ l ≤ 2 * 𝒟.C₀ * 𝒟.δ ^ k := by
    have hpow : 𝒟.δ ^ l ≤ 𝒟.δ ^ k := zpow_le_zpow_right_of_le_one₀ hδ 𝒟.δ_lt_one.le hkl
    exact mul_le_mul (by linarith [𝒟.c₀_le_C₀]) hpow (𝒟.δ_zpow_pos l).le (by linarith [𝒟.C₀_pos])
  have hratio : 2 * 𝒟.C₀ * 𝒟.δ ^ k / (𝒟.c₀ * 𝒟.δ ^ l) =
      2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ ^ (l - k)) := by
    rw [zpow_sub₀ hδ.ne']
    field_simp
  have hgrowth := hD.measure_ball_le_mul_div_rpow_logb_mul w.val
    (mul_pos hc₀ (𝒟.δ_zpow_pos l)) hle
  rw [hratio] at hgrowth
  refine (measure_mono hsub).trans (hgrowth.trans ?_)
  gcongr
  exact 𝒟.ball_subset_cube l w

/-- **The parent of a dyadic cube.** If `ν` is doubling with constant `D`, then the parent `R` of
every cube `Q` satisfies `ν(R) ≤ D (2 C₀ / (c₀ δ)) ^ (log₂ D) ν(Q)`. -/
theorem measure_cube_parent_le (hD : IsDoubling ν D) (k : ℤ) (w : 𝒟.centers (k + 1)) :
    ν (𝒟.cube k (𝒟.parent k w)) ≤
      ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * ν (𝒟.cube (k + 1) w) := by
  have hw := 𝒟.center_mem_cube (k + 1) w
  simpa only [add_sub_cancel_left, zpow_one] using
    𝒟.measure_cube_le_of_inter_nonempty hD (Int.le_add_one le_rfl)
      ⟨w.val, hw, 𝒟.cube_subset_parent k w hw⟩

end TauCeti.DyadicSystem
