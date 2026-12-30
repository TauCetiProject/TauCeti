/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
public import TauCeti.Geometry.Euclidean.Volume.UnitBall.Basic

/-!
# Shell volumes and packings in flat position spaces

A closed shell inside the injectivity radius has the Euclidean difference of ball volumes,
except for a zero-dimensional shell containing its center. Disjoint open balls of half the
separation radius give a finite packing bound in terms of total position measure.
-/

public section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal BigOperators

namespace TauCeti.HardSphere.FlatPositionSpace

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [flat : FlatPositionSpace d X]

include flat in
private theorem volume_shell_eq_sub (x : X) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) :
    volume {y : X | r₁ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r₂} =
      volume (closedBall x r₂) - volume (ball x r₁) := by
  have hset : {y : X | r₁ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r₂} = closedBall x r₂ \ ball x r₁ := by
    ext y
    simp [mem_closedBall, mem_ball, dist_eq_norm, and_comm]
  rw [hset, measure_sdiff (fun y hy ↦ (mem_ball.1 hy).le.trans h12)
    measurableSet_ball.nullMeasurableSet (volume_lt_top_of_isBounded (d := d) isBounded_ball).ne]

/-- The shell volume is the usual difference of ball volumes when the inner ball is nondegenerate
or the position space has positive dimension. -/
theorem volume_shell (x : X) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr : ENNReal.ofReal r₂ < radius d X) (h : d ≠ 0 ∨ 0 < r₁) :
    volume {y : X | r₁ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r₂} =
      unitBallVolume d * ENNReal.ofReal (r₂ ^ d - r₁ ^ d) := by
  have h₂ := h₁.trans h12
  rw [volume_shell_eq_sub (d := d) x h12, volume_closedBall_eq x hr,
    volume_closedBall_eq_unitBallVolume_mul _ h₂, finrank_euclideanSpace_fin]
  have hi : volume (ball x r₁) = unitBallVolume d * ENNReal.ofReal r₁ ^ d := by
    rcases eq_or_lt_of_le h₁ with he | hp
    · subst r₁
      simp [zero_pow (h.resolve_right (lt_irrefl _))]
    · rw [volume_ball_eq x ((ENNReal.ofReal_le_ofReal h12).trans hr.le),
        volume_ball_eq_unitBallVolume_mul _ hp, finrank_euclideanSpace_fin]
  rw [hi, ENNReal.ofReal_sub _ (pow_nonneg h₁ _), ENNReal.ofReal_pow h₁,
    ENNReal.ofReal_pow h₂, ENNReal.mul_sub (fun _ _ ↦ unitBallVolume_ne_top d)]

/-- In dimension zero the shell with inner radius zero contains the unique position and has
volume one. -/
theorem volume_shell_zero_dim [FlatPositionSpace 0 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    volume {y : X | 0 ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r} = 1 := by
  have hsame (y : X) : y = x := by
    obtain ⟨a, rfl⟩ := surjective_cover (d := 0) y
    obtain ⟨b, rfl⟩ := surjective_cover (d := 0) x
    rw [Subsingleton.elim a b]
  have hshell : {y : X | 0 ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r} = univ := by
    ext y
    simp only [hsame y, sub_self, norm_zero, le_refl, hr, and_self, mem_ofPred_eq, mem_univ]
  obtain ⟨s, hs0, hsρ⟩ := exists_between (radius_pos (d := 0) (X := X))
  have hs : 0 < s.toReal := ENNReal.toReal_pos hs0.ne' hsρ.ne_top
  have hball : ball x s.toReal = univ := by
    ext y
    simp only [hsame y, mem_ball, dist_self, hs, mem_univ]
  have hle : ENNReal.ofReal s.toReal ≤ radius 0 X := by
    simpa only [ENNReal.ofReal_toReal hsρ.ne_top] using hsρ.le
  rw [hshell, ← hball, volume_ball_eq (d := 0) x hle,
    volume_euclideanSpace_eq_dirac]
  simp [hs]

/-- The shell volume is bounded by the outer-radius derivative of the ball volume, times its
radial thickness. -/
theorem volume_shell_le (x : X) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr : ENNReal.ofReal r₂ < radius d X) (h : d ≠ 0 ∨ 0 < r₁) :
    volume {y : X | r₁ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r₂} ≤
      unitBallVolume d * ENNReal.ofReal ((d : ℝ) * r₂ ^ (d - 1) * (r₂ - r₁)) := by
  rw [volume_shell x h₁ h12 hr h]
  gcongr
  have h₂ := h₁.trans h12
  simpa only [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₁ h12 d)),
    abs_of_nonneg (sub_nonneg.mpr h12), abs_of_nonneg h₁, abs_of_nonneg h₂,
    max_eq_left h12, mul_comm (r₂ - r₁), mul_assoc] using
    (abs_pow_sub_pow_le (a := r₂) (b := r₁) (n := d))

/-- Disjoint open half-radius balls bound the size of a finite separated family by the total
position volume. Equality of the separation with twice the injectivity radius is allowed. -/
theorem packing_bound {ι : Type*} [Fintype ι] (x : ι → X) {ε : ℝ} (hε : 0 < ε)
    (hρ : ENNReal.ofReal ε ≤ 2 * radius d X)
    (hsep : Pairwise fun i j ↦ ε ≤ ‖x i - x j‖) :
    (Fintype.card ι : ℝ≥0∞) * (unitBallVolume d * ENNReal.ofReal (ε / 2) ^ d) ≤
      volume (univ : Set X) := by
  have hhalf : ENNReal.ofReal (ε / 2) ≤ radius d X := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
      ENNReal.div_le_iff (by norm_num) (by simp)]
    simpa only [mul_comm] using hρ
  have hpos : 0 < ε / 2 := by positivity
  have hd : Pairwise fun i j ↦ Disjoint (ball (x i) (ε / 2)) (ball (x j) (ε / 2)) := by
    intro i j hij
    apply ball_disjoint_ball
    convert hsep hij using 1 <;> [ring; rw [dist_eq_norm]]
  calc
    _ = ∑ i : ι, volume (ball (x i) (ε / 2)) := by
      simp only [volume_ball_eq _ hhalf, volume_ball_eq_unitBallVolume_mul _ hpos,
        finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = volume (⋃ i, ball (x i) (ε / 2)) := by
      classical
      rw [measure_iUnion hd (fun _ ↦ measurableSet_ball), tsum_fintype]
    _ ≤ _ := measure_mono (subset_univ _)

/-- A separated family cannot have cardinality greater than the total volume divided by the
volume of one open half-radius ball. -/
theorem not_pairwise_of_volume_div_lt_card {ι : Type*} [Fintype ι] (x : ι → X) {ε : ℝ}
    (hε : 0 < ε) (hρ : ENNReal.ofReal ε ≤ 2 * radius d X)
    (hcard : volume (univ : Set X) / (unitBallVolume d * ENNReal.ofReal (ε / 2) ^ d) <
      Fintype.card ι) :
    ¬ Pairwise fun i j ↦ ε ≤ ‖x i - x j‖ := by
  intro hsep
  have hpos : 0 < ε / 2 := by positivity
  apply (not_le_of_gt hcard)
  exact (ENNReal.le_div_iff_mul_le (Or.inl (unitBallVolume_mul_ofReal_pow_ne_zero d hpos))
    (Or.inl (unitBallVolume_mul_ofReal_pow_ne_top d _))).2 (packing_bound x hε hρ hsep)

end TauCeti.HardSphere.FlatPositionSpace
