/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.CentralBallRadius
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Worked examples: one ball of the Boolean model containing a fixed ball

In the plane, let the radius be `1` or `4` with probability `1 / 2` each. A ball that contains
`ball 0 1` is a ball of radius `4` centred in `closedBall 0 3`, or a ball of radius `1` centred
at `0`, which has probability `0`. So the exponent is `9 π γ / 2`, while the lower bound by the tail
moment of the radius has the exponent `γ (1 / 4) π (4 ^ 2 / 2) = 2 π γ`.

* `TauCeti.booleanLaw_setOf_ball_subset_ball_ne_zero_fin_two`: the exact probability that some ball
  contains `ball 0 1`, and its lower bound.
* `TauCeti.booleanLaw_setOf_two_lt_centralBallRadius`: some ball of radius larger than `2` is
  centred in the ball of half its radius with probability `1 - exp (-2 π γ)`.
* `TauCeti.booleanLaw_setOf_ball_subset_ball_ne_zero_fin_zero_ne`: a negative control for the
  hypothesis `d ≥ 1`. On a point, a ball of radius `1` contains `ball 0 2`, but the formula gives
  probability `0`.
-/

public section

open MeasureTheory Measure Metric Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

open scoped Classical in
/-- Integrate a function on a measurable set of radii for the equally weighted two-atom law. -/
private theorem lintegral_two_atom (f : ℝ → ℝ≥0∞) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ ρ in s, f ρ ∂((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4) =
      (2⁻¹ : ℝ≥0∞) * (if (1 : ℝ) ∈ s then f 1 else 0) +
        (2⁻¹ : ℝ≥0∞) * (if (4 : ℝ) ∈ s then f 4 else 0) := by
  classical
  rw [← lintegral_indicator hs]
  simp [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def,
    smul_eq_mul, Set.indicator_apply, mul_ite]

/-- The weighted area of a disc of radius `r` is half its area. -/
private theorem half_mul_ofReal_pi_mul_sq (r : ℝ) (hr : 0 ≤ r) :
    (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) =
      ENNReal.ofReal (r ^ 2 * Real.pi / 2) := by
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- In the plane, with radii `1` and `4` of probability `1 / 2`, some ball contains `ball 0 1`
with probability `1 - exp (-9 π γ / 2)`, and the general lower bound is `1 - exp (-2 π γ)`. -/
theorem booleanLaw_setOf_ball_subset_ball_ne_zero_fin_two (γ : ℝ≥0) :
    booleanLaw 2 γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
        {μ | μ {p | ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ ball p.1 p.2} ≠ 0} =
          1 - ENNReal.expNeg (γ * ENNReal.ofReal (9 * Real.pi / 2)) ∧
      1 - (ENNReal.expNeg (γ * ENNReal.ofReal (2 * Real.pi)) : ℝ≥0∞) ≤
        booleanLaw 2 γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
          {μ | μ {p | ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ ball p.1 p.2} ≠ 0} := by
  have h := isPoissonRandomMeasure_booleanLaw 2 γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
  have h1 : ∫⁻ ρ, volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ρ - 1))
      ∂((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4) = ENNReal.ofReal (9 * Real.pi / 2) := by
    rw [← Measure.restrict_univ (μ := (2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4),
      lintegral_two_atom _ MeasurableSet.univ]
    simp only [mem_univ, ite_true, EuclideanSpace.volume_closedBall_fin_two, sub_self,
      ENNReal.ofReal_zero, zero_pow two_ne_zero, zero_mul, mul_zero, zero_add]
    rw [half_mul_ofReal_pi_mul_sq _ (by norm_num)]
    congr 1
    ring
  have h2 : 2⁻¹ ^ 2 * volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) *
      ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4 : Measure ℝ).radiusTail 2 (2 * 1) =
        ENNReal.ofReal (2 * Real.pi) := by
    rw [radiusTail_def, lintegral_two_atom _ measurableSet_Ici]
    have htail : (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal 4 ^ 2) = 8 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_ofNat 8]
      congr 1
      norm_num
    rw [ite_eq_right (by norm_num [mem_Ici]), ite_eq_left (by norm_num [mem_Ici]), mul_zero,
      zero_add, htail, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul]
    have hcoef : (2⁻¹ : ℝ≥0∞) ^ 2 * 8 = 2 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 8,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      norm_num
    rw [mul_right_comm, hcoef, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hle := h.one_sub_expNeg_le_measure_ball_subset_ball_ne_zero 0 1
  rw [finrank_euclideanSpace_fin, h2] at hle
  exact ⟨(h.measure_ball_subset_ball_ne_zero_eq_one_sub_expNeg 0 one_pos).trans (by rw [h1]), hle⟩

/-- For the same radii, only the balls of radius `4` are larger than `2`, and one of them is centred
in the ball of radius `2` about the origin with probability `1 - exp (-2 π γ)`. -/
theorem booleanLaw_setOf_two_lt_centralBallRadius (γ : ℝ≥0) :
    booleanLaw 2 γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
      {μ | ENNReal.ofReal 2 < μ.centralBallRadius} =
        1 - ENNReal.expNeg (γ * ENNReal.ofReal (2 * Real.pi)) := by
  have h : ∫⁻ ρ in Ioi (2 : ℝ), volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ / 2))
      ∂((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4) =
        ENNReal.ofReal (2 * Real.pi) := by
    rw [lintegral_two_atom _ measurableSet_Ioi]
    rw [ite_eq_right (by norm_num [mem_Ioi]), ite_eq_left (by norm_num [mem_Ioi]),
      mul_zero, zero_add, EuclideanSpace.volume_ball_fin_two,
      half_mul_ofReal_pi_mul_sq _ (by positivity)]
    congr 1
    ring
  rw [← h]
  exact (isPoissonRandomMeasure_booleanLaw 2 γ _).measure_setOf_ofReal_lt_centralBallRadius 2

/-- Negative control for the nontriviality of the space in
`TauCeti.Probability.IsPoissonRandomMeasure.measure_ball_subset_ball_ne_zero_eq_one_sub_expNeg`:
on a point, with balls of radius `1`, some ball contains `ball 0 2` with positive probability, while
the formula gives `0`. -/
theorem booleanLaw_setOf_ball_subset_ball_ne_zero_fin_zero_ne {γ : ℝ≥0} (hγ : γ ≠ 0) :
    booleanLaw 0 γ (dirac 1)
        {μ | μ {p | ball (0 : EuclideanSpace ℝ (Fin 0)) 2 ⊆ ball p.1 p.2} ≠ 0} ≠
      1 - ENNReal.expNeg
        (γ * ∫⁻ ρ, volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) (ρ - 2)) ∂dirac 1) := by
  have hset : {p : EuclideanSpace ℝ (Fin 0) × ℝ | ball 0 2 ⊆ ball p.1 p.2} = univ ×ˢ Ioi 0 := by
    ext ⟨c, ρ⟩
    rw [Subsingleton.elim c 0, mem_ofPred_eq, mem_prod, and_iff_right (mem_univ _), mem_Ioi]
    refine ⟨fun h ↦ dist_nonneg.trans_lt (h (mem_ball_self two_pos)), fun h x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    exact mem_ball_self h
  have h := (isPoissonRandomMeasure_booleanLaw 0 γ (dirac 1))
    |>.measure_apply_ne_zero_eq_one_sub_expNeg (A := univ ×ˢ Ioi 0) (.prod .univ measurableSet_Ioi)
  rw [hset, lintegral_dirac, closedBall_of_neg (by norm_num), measure_empty, mul_zero,
    ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self]
  refine h.trans_ne (tsub_pos_of_lt (ENNReal.expNeg_lt_one ?_)).ne'
  rw [smul_apply, prod_prod, ENNReal.smul_def, smul_eq_mul, dirac_apply_of_mem (by norm_num)]
  simpa using ⟨hγ, NeZero.ne (volume : Measure (EuclideanSpace ℝ (Fin 0)))⟩

end TauCeti
