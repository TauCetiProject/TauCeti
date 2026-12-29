/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.OneBall
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Worked examples: one ball of the Boolean model covering a ball

In the plane, let the radius be `1` or `4` with probability `1 / 2` each. A ball covering `ball 0 1`
is a ball of radius `4` centred in `closedBall 0 3`, or a ball of radius `1` centred at `0`, which
has probability `0`. So the exponent is `9 π γ / 2`, while the lower bound of
`TauCeti.booleanLaw_oneBall` has the exponent `γ (1 / 4) π (4 ^ 2 / 2) = 2 π γ`.

* `TauCeti.booleanLaw_covers_unit_disc`: the exact probability and its lower bound.
* `TauCeti.booleanLaw_inner_gt_two`: some ball of radius larger than `2` is centred in the ball of
  half its radius with probability `1 - exp (-2 π γ)`.
* `TauCeti.booleanLaw_fin_zero_covers_ne`: a negative control for the hypothesis `d ≥ 1`. On a
  point, a ball of radius `1` covers `ball 0 2`, but the formula gives probability `0`.
-/

public section

open MeasureTheory Measure Metric Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

/-- In the plane, with radii `1` and `4` of probability `1 / 2`, one ball covers `ball 0 1` with
probability `1 - exp (-9 π γ / 2)`, and the general lower bound is `1 - exp (-2 π γ)`. -/
theorem booleanLaw_covers_unit_disc (γ : ℝ≥0) :
    booleanLaw 2 γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
        {μ | μ {p | ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ ball p.1 p.2} ≠ 0} =
          1 - ENNReal.expNeg (γ * ENNReal.ofReal (9 * Real.pi / 2)) ∧
      1 - (ENNReal.expNeg (γ * ENNReal.ofReal (2 * Real.pi)) : ℝ≥0∞) ≤
        booleanLaw 2 γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
          {μ | μ {p | ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ ball p.1 p.2} ≠ 0} := by
  have h := booleanLaw_oneBall one_le_two γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
    one_pos 0
  have h1 : ∫⁻ ρ, volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ρ - 1))
      ∂((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4) = ENNReal.ofReal (9 * Real.pi / 2) := by
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.smul_def, smul_eq_mul]
    rw [sub_self, ENNReal.ofReal_zero, zero_pow two_ne_zero, zero_mul, mul_zero, zero_add,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  have h2 : 2⁻¹ ^ 2 * volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) *
      ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4 : Measure ℝ).radiusTail 2 (2 * 1) =
        ENNReal.ofReal (2 * Real.pi) := by
    rw [radiusTail_def, ← lintegral_indicator measurableSet_Ici]
    simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      EuclideanSpace.volume_ball_fin_two, ENNReal.smul_def, smul_eq_mul]
    rw [indicator_of_notMem (by norm_num), indicator_of_mem (by norm_num [mem_Ici]), mul_zero,
      zero_add, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h1, h2] at h
  exact ⟨h.1, h.2.1⟩

/-- For the same radii, only the balls of radius `4` are larger than `2`, and one of them is centred
in the ball of radius `2` about the origin with probability `1 - exp (-2 π γ)`. -/
theorem booleanLaw_inner_gt_two (γ : ℝ≥0) :
    booleanLaw 2 γ ((2⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 4)
      {μ | ENNReal.ofReal 2 < μ.innerRadius} =
        1 - ENNReal.expNeg (γ * ENNReal.ofReal (2 * Real.pi)) := by
  simp only [ofReal_lt_innerRadius_iff]
  rw [(booleanLaw_oneBall one_le_two γ _ one_pos 2).2.2, ← lintegral_indicator measurableSet_Ioi]
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  rw [indicator_of_notMem (by norm_num), indicator_of_mem (by norm_num [mem_Ioi]), smul_zero,
    zero_add, EuclideanSpace.volume_ball_fin_two, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.ofReal_coe_nnreal (p := 2⁻¹), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 5
  push_cast
  ring

/-- Negative control for `d ≥ 1` in `TauCeti.booleanLaw_oneBall`: on a point, with balls of radius
`1`, some ball covers `ball 0 2` with positive probability, while the formula gives `0`. -/
theorem booleanLaw_fin_zero_covers_ne {γ : ℝ≥0} (hγ : γ ≠ 0) :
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
  have h := (isPoissonRandomMeasure_booleanLaw 0 γ (dirac 1)).measure_apply_ne_zero_eq
    (A := univ ×ˢ Ioi 0) (.prod .univ measurableSet_Ioi)
  rw [hset, lintegral_dirac, closedBall_of_neg (by norm_num), measure_empty, mul_zero,
    ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self]
  refine h.trans_ne (tsub_pos_of_lt (ENNReal.expNeg_lt_one ?_)).ne'
  rw [smul_apply, prod_prod, ENNReal.smul_def, smul_eq_mul, dirac_apply_of_mem (by norm_num)]
  simpa using ⟨hγ, NeZero.ne (volume : Measure (EuclideanSpace ℝ (Fin 0)))⟩

end TauCeti
